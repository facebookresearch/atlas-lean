/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.DiploidLikelihood
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Rigidity of ancestry reparametrizations with opposite markers

A pure individual forces the corresponding row of the change matrix to be
stochastic. A marker with frequencies one and zero in two populations then
forces their rows to have disjoint supports.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.3.
-/

@[expose] public section

open Finset Set Matrix
open scoped BigOperators

namespace Domains.Biology.PopulationGenetics.AdmixtureMLE

/-- Pure sample rows force nonnegative row-stochastic changes of basis.

Derived here by multiplying a unit row by the change matrix.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Condition (2) and Corollary 5.3. -/
theorem stochastic_of_pure {I J K : Type*} [Fintype K] [DecidableEq K]
    (q : Factors I J K) (S B : Matrix K K ℝ)
    (pureRows : ∀ k, ∃ i, ∀ j, q.Q i j = if j = k then 1 else 0)
    (h : Valid (transform q S B)) : (∀ k j, 0 ≤ S k j) ∧ ∀ k, ∑ j, S k j = 1 := by
  have row (k : K) : ∃ i, ∀ j, (transform q S B).Q i j = S k j := by
    obtain ⟨i, hi⟩ := pureRows k
    refine ⟨i, fun j => ?_⟩
    simp [transform, Matrix.mul_apply, hi, ite_mul]
  constructor
  · intro k j
    obtain ⟨i, hi⟩ := row k
    simpa only [hi] using h.1 i j
  · intro k
    obtain ⟨i, hi⟩ := row k
    simpa only [hi] using h.2.1 i

/-- If each pair of populations is separated by a marker that is one in the
first and zero in the second, the rows of any admissible stochastic change
have pairwise disjoint supports, and hence the matrix is a permutation.

Derived here via the extreme values of convex averages. For `K≥3`, the source's
markers `e_k + a e_j` imply the opposite-marker property by choosing `j`
different from both rows; this argument needs no distinctness of their `a`s.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.3. -/
theorem opposite_markers_permutation {K J : Type*} [Fintype K] [DecidableEq K]
    (S : Matrix K K ℝ) (P V : Matrix K J ℝ)
    (hS : ∀ k l, 0 ≤ S k l) (hsum : ∀ k, ∑ l, S k l = 1)
    (hV : ∀ l j, V l j ∈ Set.Icc 0 1) (hP : S * V = P)
    (anchors : ∀ k l, k ≠ l → ∃ j, P k j = 1 ∧ P l j = 0) :
    ∃ e : Equiv.Perm K, ∀ k l, S k l = if l = e k then 1 else 0 := by
  classical
  have hzero (k l : K) (j : J) (h : P k j = 0) (hp : 0 < S k l) : V l j = 0 := by
    have hsum' : (∑ u, S k u * V u j) = 0 := by
      rw [← Matrix.mul_apply, hP, h]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (hS k u) (hV u j).1)).mp hsum' l (mem_univ l)
    exact (mul_eq_zero.mp hterm).resolve_left hp.ne'
  have hone (k l : K) (j : J) (h : P k j = 1) (hp : 0 < S k l) : V l j = 1 := by
    have hsum' : (∑ u, S k u * (1 - V u j)) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [sum_sub_distrib, hsum, ← Matrix.mul_apply, hP, h, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (hS k u) (sub_nonneg.mpr (hV u j).2))).mp hsum' l (mem_univ l)
    linarith [(mul_eq_zero.mp hterm).resolve_left hp.ne']
  have disjoint (k l u : K) (hne : k ≠ l) (hk : 0 < S k u) (hl : 0 < S l u) : False := by
    obtain ⟨j, hjk, hjl⟩ := anchors k l hne
    linarith [hone k u j hjk hk, hzero l u j hjl hl]
  have row_pos (k : K) : ∃ u, 0 < S k u := by
    by_contra! h
    have hh : (∑ u, S k u) = 0 := by
      apply Finset.sum_eq_zero
      exact fun u _ => le_antisymm (h u) (hS k u)
    linarith [hsum k]
  choose f hf using row_pos
  have hf_inj : Function.Injective f := by
    intro k l he
    by_contra hn
    exact disjoint k l (f k) hn (hf k) (he ▸ hf l)
  let e := Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  refine ⟨e, fun k u => ?_⟩
  have hother (v : K) (hv : v ≠ f k) : S k v = 0 := by
    have ⟨l, hl⟩ := e.surjective v
    change f l = v at hl
    refine le_antisymm (le_of_not_gt fun hs => ?_) (hS k v)
    have hn : k ≠ l := by
      intro hk
      exact hv (hl.symm.trans (congrArg f hk.symm))
    exact disjoint k l v hn hs (hl ▸ hf l)
  change S k u = if u = f k then 1 else 0
  by_cases he : u = f k
  · subst u
    rw [ite_eq_left rfl, ← hsum k]
    symm
    exact sum_eq_single (f k) (fun v _ hv => hother v hv) (by simp)
  · rw [ite_eq_right he, hother u he]

/-- For at least three ancestral populations, the paired-marker hypotheses
in Corollary 5.3 force an admissible inverse-pair reparametrization to be a
permutation. The different mixture coefficients need not be distinct.

Derived here by choosing the marker's secondary population away from both
rows being separated. The two-population case uses its separate anchor test.

Source: Heinzel, <https://arxiv.org/abs/2507.19564v1>, Corollary 5.3. -/
theorem paired_markers_permutation {I J K : Type*} [Fintype K] [DecidableEq K]
    (q : Factors I J K) (S B : Matrix K K ℝ) (hK : 3 ≤ Fintype.card K)
    (hInv : S * B = 1) (h : Valid (transform q S B))
    (pureRows : ∀ k, ∃ i, ∀ j, q.Q i j = if j = k then 1 else 0)
    (markers : ∀ k l, k ≠ l → ∃ j a, 0 < a ∧ a < 1 ∧
      ∀ r, q.P r j = if r = k then 1 else if r = l then a else 0) :
    ∃ e : Equiv.Perm K, ∀ k l, S k l = if l = e k then 1 else 0 := by
  obtain ⟨hn, hs⟩ := stochastic_of_pure q S B pureRows h
  have hProd : S * (B * q.P) = q.P := by rw [← Matrix.mul_assoc, hInv, Matrix.one_mul]
  refine opposite_markers_permutation S q.P (B * q.P) hn hs h.2.2 hProd ?_
  intro k l hkl
  have third : ∃ r, r ≠ k ∧ r ≠ l := by
    by_contra! hnot
    have sub : (Finset.univ : Finset K) ⊆ {k,l} := by
      intro r _
      by_cases hr : r = k
      · simp [hr]
      · simp [hnot r hr]
    have hc := Finset.card_le_card sub
    simp [hkl] at hc
    omega
  obtain ⟨r, hrk, hrl⟩ := third
  obtain ⟨j, a, _, _, hj⟩ := markers k r hrk.symm
  exact ⟨j, by simp [hj], by simp [hj, hkl.symm, hrl.symm]⟩

end Domains.Biology.PopulationGenetics.AdmixtureMLE
