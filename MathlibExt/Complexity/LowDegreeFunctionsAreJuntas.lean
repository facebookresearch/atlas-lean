/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut
public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def D {n} (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :=
  cubeVal (x i) * ((f x - f (flipCoord x i)) / 2)
private lemma drop {n k} {f : BoolCube n → ℝ} (h : MultilinearDegreeLE n f (k + 1)) (i : Fin n) :
    MultilinearDegreeLE n (D f i) k := by
  intro S hs; unfold D; rw [boolFourierCoeff_coordDerivative]; split_ifs with hi
  · rfl
  · exact h _ (by rw [card_insert_of_notMem hi]; omega)
private lemma mass {n} (k : ℕ) (f : BoolCube n → ℝ) (h : MultilinearDegreeLE n f k)
    (nz : ∃ x, f x ≠ 0) : 1 / (2 : ℝ)^k ≤ 𝔼 x, if f x ≠ 0 then (1 : ℝ) else 0 := by
  classical
  induction k generalizing f with
  | zero =>
    have c (x) : f x = boolFourierCoeff n f ∅ := by
      rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single ∅]
      · simp
      · intro S _ ne; simp [h S (card_pos.mpr (nonempty_iff_ne_empty.mpr ne))]
      · simp
    obtain ⟨x,hx⟩ := nz; rw [c x] at hx; simp [c,hx]
  | succ k ih =>
    by_cases diff : ∃ i x, D f i x ≠ 0
    · obtain ⟨i,x,hx⟩ := diff; have lo := ih (D f i) (drop h i) ⟨x,hx⟩
      let weight (x) : ℝ := if f x ≠ 0 then 1 else 0
      have cmp (x) : (if D f i x ≠ 0 then (1 : ℝ) else 0) ≤ weight x + weight (flipCoord x i) := by
        by_cases a : f x = 0 <;> by_cases b : f (flipCoord x i) = 0 <;>
          simp [weight,D,a,b]; split <;> norm_num
      have up := Finset.expect_le_expect (s := univ) (fun x _ => cmp x)
      rw [expect_add_distrib,expect_comp_flipCoord] at up
      change 1 / (2:ℝ)^(k + 1) ≤ 𝔼 x, weight x
      rw [pow_succ,div_mul_eq_div_div]; linarith
    · push Not at diff
      have zero S (hi : S.Nonempty) : boolFourierCoeff n f S = 0 := by
        obtain ⟨i,mem⟩ := hi
        have eq : D f i = fun _ => 0 := funext (diff i)
        have e := boolFourierCoeff_coordDerivative f i (S.erase i)
        change boolFourierCoeff n (D f i) (S.erase i) = _ at e
        simpa [eq,insert_erase mem] using e.symm
      have c (x) : f x = boolFourierCoeff n f ∅ := by
        rw [← sum_boolFourierCoeff_mul_cubeChi f x,sum_eq_single ∅]
        · simp
        · intro S _ ne; simp [zero _ (nonempty_iff_ne_empty.mpr ne)]
        · simp
      obtain ⟨x,hx⟩ := nz; rw [c x] at hx; simpa [c,hx] using
        (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) : 1 / (2:ℝ)^(k + 1) ≤ 1 / 1)

/-- **Bounded degree forces an exact junta.** Let a Boolean sign function have Fourier degree
at most $d$. There is a set of at most $d\,2^{d-1}$ input coordinates whose values determine
its output everywhere. This is exact dependence, not approximation in Hamming distance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §§3.1–3.2, Theorem 3.4, Lemma 3.5 and Proposition 3.6, pp. 70–71. -/
theorem low_degree_junta {n d : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (degree : MultilinearDegreeLE n f d) : ∃ J : Finset (Fin n), J.card ≤ d * 2^(d-1) ∧
      ∀ x y : BoolCube n, (∀ i ∈ J, x i = y i) → f x = f y := by
  classical
  let J := univ.filter fun i => ∃ x, D f i x ≠ 0
  have small i (hi : i ∈ J) : 1/(2 : ℝ)^(d-1) ≤ boolInfluence f i := by
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    have deg : MultilinearDegreeLE n (D f i) (d-1) := by
      intro S hs; unfold D; rw [boolFourierCoeff_coordDerivative]; split_ifs with h
      · rfl
      · exact degree _ (by rw [card_insert_of_notMem h]; omega)
    have h := mass (d-1) (D f i) deg ⟨x,hx⟩
    rw [boolInfluence_eq_expect_ite_ne hf]
    have nz (x : BoolCube n) : D f i x ≠ 0 ↔ f (flipCoord x i) ≠ f x := by
      cases e : x i <;> simp [D,e,sub_ne_zero,ne_comm]
    simpa only [nz] using h
  refine ⟨J,?_,?_⟩
  · have lo := sum_le_sum (s := J) fun i hi => small i hi
    have up := (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun i _ _ => boolInfluence_nonneg f i)).trans
      (boolTotalInfluence_le_degree hf degree)
    simp only [sum_const,nsmul_eq_mul] at lo
    have real : (J.card : ℝ) ≤ d * (2:ℝ)^(d-1) := by
      apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(d-1))).mp
      simpa only [one_div,div_eq_mul_inv,one_mul] using lo.trans up
    exact_mod_cast real
  · intro x y agree
    rw [← sum_boolFourierCoeff_mul_cubeChi f x, ← sum_boolFourierCoeff_mul_cubeChi f y]
    apply sum_congr rfl; intro S _
    by_cases sub : S ⊆ J
    · congr 1; exact prod_congr rfl fun i hi => congrArg cubeVal (agree i (sub hi))
    · obtain ⟨i,mem,notin⟩ := not_subset.mp sub
      have eq : D f i = fun _ => 0 := by
        funext w; by_contra ne; exact notin (mem_filter.mpr ⟨mem_univ _,w,ne⟩)
      have e := boolFourierCoeff_coordDerivative f i (S.erase i)
      change boolFourierCoeff n (D f i) (S.erase i) = _ at e
      have z : boolFourierCoeff n f S = 0 := by simpa [eq,insert_erase mem] using e.symm
      simp [z]

end BooleanCube
