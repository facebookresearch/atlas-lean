/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1023.lean` (the definition `F` and the statements of
`exactAsymptotic` and `binomialForm`, there `erdos_1023` and `erdos_1023.variants.hunter`):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Data.Finset.SubfamilyUnionFree
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import MathlibExt.Combinatorics.SetFamily.UnionFreeCentralBinomial
import MathlibExt.Probability.LocalDeMoivreLaplace
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Exact asymptotic for Erdős Problem 1023

`F` is the maximal size of a subfamily-union-free family on `{1, …, n}`.
`binomialForm_holds` proves `F n ~ n.choose (n / 2)`, and `exactAsymptotic_holds` proves
`exactAsymptotic` with constant `√(2 / π)`.
The middle layer gives the lower bound, Kleitman's bound for Problem 447
provides the upper bound, and the local De Moivre–Laplace theorem gives the
middle-binomial asymptotic.

Source record `FC-ErdosProblem1023`, ported from FormalConjectures `ErdosProblems/1023.lean`.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1023Wanted

open MathlibExt.Combinatorics.UnionFreeFamiliesErdosProblem447Wanted

/-- For a natural number $n$, $F(n)$ is the maximal size of a family of subsets of $\{1,\dots,n\}$
such that no set in this family is the union of other members of the family. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m}

/-- For a natural number $n$, let $F(n)$ be the maximal size of a family of subsets of
$\{1,\dots,n\}$ such that no set in the family is the union of other members of the family. The
exact asymptotic is that there is a constant $c > 0$ with $F(n) \sim c\,2^n/n^{1/2}$ as
$n \to \infty$. -/
def exactAsymptotic : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ((fun n : ℕ => (F n : ℝ)) ~[atTop]
      (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ)))

/-- For a natural number $n$, let $F(n)$ be the maximal size of a family of subsets of
$\{1,\dots,n\}$ such that no set in the family is the union of other members of the family. The
binomial form is $F(n) \sim \binom{n}{\lfloor n/2 \rfloor}$ as $n \to \infty$. -/
def binomialForm : Prop :=
  (fun n : ℕ => (F n : ℝ)) ~[atTop]
    (fun n : ℕ => (n.choose (n / 2) : ℝ))

private lemma middle_le_F (n : ℕ) : n.choose (n / 2) ≤ F n := by
  classical
  let L := (Finset.Icc 1 n).powersetCard (n / 2)
  have hL : L.SubfamilyUnionFree := by
    intro A hA T hT hne heq
    obtain ⟨B, hB⟩ := hne
    have hBA : B ⊆ A := heq ▸ Finset.le_sup (f := id) hB
    have hBL := (Finset.mem_erase.mp (hT hB)).2
    have hcard : A.card = B.card :=
      (Finset.mem_powersetCard.mp hA).2.trans (Finset.mem_powersetCard.mp hBL).2.symm
    have hEq := Finset.eq_of_subset_of_card_le hBA hcard.le
    exact (Finset.mem_erase.mp (hT hB)).1 hEq
  apply le_csSup
  · refine ⟨(Finset.Icc 1 n).powerset.card, ?_⟩
    rintro m ⟨S, hS, _, rfl⟩
    exact Finset.card_le_card hS
  · refine ⟨L, fun A hA => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1, hL, ?_⟩
    simp [L]

private lemma F_le_unionFreeMaximum (n : ℕ) :
    F n ≤ maxUnionFreeSize n := by
  classical
  let e : Fin n ↪ ℕ := ⟨fun i => i.val + 1, fun i j h => by
    change i.val + 1 = j.val + 1 at h
    exact Fin.ext (Nat.add_right_cancel h)⟩
  have he : Finset.univ.map e = Finset.Icc 1 n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      simp only [Finset.mem_Icc]
      change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
      omega
    · intro hx
      obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
      refine Finset.mem_map.mpr ⟨⟨x - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      change x - 1 + 1 = x
      omega
  let r (A : Finset ℕ) := A.preimage e e.injective.injOn
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset _, by simp [Finset.SubfamilyUnionFree], rfl⟩
  · rintro k ⟨S, hS, hfree, rfl⟩
    have recover (A : Finset ℕ) (hA : A ∈ S) : (r A).map e = A := by
      have hsub : A ⊆ Finset.univ.map e := he.symm ▸ Finset.mem_powerset.mp (hS hA)
      obtain ⟨U, _, rfl⟩ := Finset.subset_map_iff.mp hsub
      exact congrArg (fun V => V.map e) (Finset.preimage_map e U)
    have rinj : Set.InjOn r (S : Set (Finset ℕ)) := by
      intro A hA B hB h
      have hmap := congrArg (fun V => V.map e) h
      simpa only [recover A hA, recover B hB] using hmap
    have hR : IsUnionFree (S.image r) := by
      rintro A hA B hB C hC _ hAC hBC hU
      obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.mp hC
      have hAC' : A₀ ≠ C₀ := fun h => hAC (congrArg r h)
      have hBC' : B₀ ≠ C₀ := fun h => hBC (congrArg r h)
      have hU' : A₀ ∪ B₀ = C₀ := by
        have hmap := congrArg (fun V => V.map e) hU
        simpa only [Finset.map_union, recover A₀ hA₀, recover B₀ hB₀, recover C₀ hC₀]
          using hmap
      apply hfree C₀ hC₀ {A₀, B₀}
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD
        · exact Finset.mem_erase.mpr ⟨hAC', hA₀⟩
        · obtain rfl := Finset.mem_singleton.mp hD
          exact Finset.mem_erase.mpr ⟨hBC', hB₀⟩
      · simp
      · simpa only [Finset.sup_insert, Finset.sup_singleton, id_eq] using hU'
    rw [← Finset.card_image_of_injOn rinj]
    apply le_csSup
    · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
      rintro m ⟨T, _, rfl⟩
      exact Finset.card_le_univ T
    · exact ⟨S.image r, hR, rfl⟩

/-- **Asymptotic of the largest union-free family by the middle binomial coefficient.** For
$n \ge 1$, let $F(n)$ be the maximal size of a family of subsets of $\{1,\dots,n\}$ such that no set
in the family is the union of other members of the family. Then
$F(n) \sim \binom{n}{\lfloor n/2 \rfloor}$ as $n \to \infty$. Erdős Problem #1023 (T. F. Bloom,
erdosproblems.com) attributes to Hunter the observation that this follows from the solution to Erdős
Problem #447, which Erdős Problem #447 attributes to Kleitman [Kl71].

Source: T. F. Bloom, Erdős Problem #1023, <https://www.erdosproblems.com/1023>, accessed 2026-12-08:
the definition of $F(n)$ and the attribution of the observation to Hunter.

Source: T. F. Bloom, Erdős Problem #447, <https://www.erdosproblems.com/447>, accessed 2026-12-08:
the attribution of its solution to Kleitman [Kl71].
-/
public theorem binomialForm_holds : binomialForm := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hpos (n : ℕ) : (0 : ℝ) < n.choose (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n => ?_, fun x hx => ?_⟩
  · apply hx.trans_le
    apply (le_div_iff₀ (hpos n)).mpr
    rw [one_mul]
    change (n.choose (n / 2) : ℝ) ≤ (F n : ℝ)
    exact_mod_cast middle_le_F n
  · have hε : 0 < (x - 1) / 2 := by linarith
    filter_upwards [maxUnionFreeSizeCentralBinomial_holds ((x - 1) / 2) hε] with n hn
    apply (div_lt_iff₀ (hpos n)).mpr
    have hF : (F n : ℝ) ≤ maxUnionFreeSize n := by
      exact_mod_cast F_le_unionFreeMaximum n
    exact (hF.trans hn).trans_lt (mul_lt_mul_of_pos_right (by linarith) (hpos n))

private lemma middle_isEquivalent :
    (fun n : ℕ => (n.choose (n / 2) : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 / Real.pi) * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) := by
  have hz := ProbabilityTheory.localDMLIndex_standardized_tendsto (0 : ℝ)
  have hindex (n : ℕ) : ProbabilityTheory.localDMLIndex 0 n = n / 2 := by
    simp only [ProbabilityTheory.localDMLIndex, zero_mul, zero_div, add_zero]
    exact Nat.floor_div_eq_div n 2
  have h := ProbabilityTheory.binomProbHalf_isEquivalent_fixedGaussian tendsto_id hz
  simp only [ProbabilityTheory.binomProbHalf, hindex, id_eq, zero_pow (by decide : 2 ≠ 0),
    zero_div, neg_zero, Real.exp_zero, mul_one] at h
  have hmul := h.mul (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (2 : ℝ) ^ n))
  have hchoose : (fun n : ℕ => (n.choose (n / 2) : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 / (Real.pi * (n : ℝ))) * 2 ^ n) := by
    apply hmul.congr_left
    exact Eventually.of_forall fun n => div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))
  apply hchoose.congr_right
  apply Eventually.of_forall
  intro n
  change Real.sqrt (2 / (Real.pi * (n : ℝ))) * 2 ^ n =
    Real.sqrt (2 / Real.pi) * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ)
  rw [Real.sqrt_div (by positivity) (Real.pi * (n : ℝ)),
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div (by positivity) Real.pi,
    ← Real.sqrt_eq_rpow]
  ring

/-- **Exact asymptotic for Erdős Problem 1023.** For $n \ge 1$, let $F(n)$ be the maximal size of a
family of subsets of $\{1,\dots,n\}$ such that no set in the family is the union of other members of
the family. Then there is a constant $c > 0$ with $F(n) \sim c\,2^n/n^{1/2}$ as $n \to \infty$.

Source: T. F. Bloom, Erdős Problem #1023, <https://www.erdosproblems.com/1023>, accessed 2026-12-08:
the definition of $F(n)$ and the question whether such a constant exists.
-/
public theorem exactAsymptotic_holds : exactAsymptotic := by
  exact ⟨Real.sqrt (2 / Real.pi), Real.sqrt_pos.mpr (by positivity),
    binomialForm_holds.trans middle_isEquivalent⟩

end MathlibExt.Combinatorics.ErdosProblem1023Wanted
