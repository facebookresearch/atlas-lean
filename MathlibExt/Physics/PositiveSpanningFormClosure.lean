/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Positive spanning sets and first-order form closure

The linear and dual tests characterize positive spanning, and positive dimension requires
at least one more generator than the dimension. Coordinate vectors together with their
negative sum attain this bound.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), May 2017 author preprint: Definition 12.1 and fact 2 (pp. 462–463) for
item 3, and §12.1.7.1–12.1.7.2 (pp. 478–480) for items 1 and 2 when the vectors are contact
wrenches in ℝ³ or ℝ⁶. Items 1 and 2 for general `n` are derived here.
-/

open Matrix Set

namespace MathlibExt.Physics

private lemma columns_mulVec {n j : ℕ} (a : Fin j → Fin n → ℝ) (k : Fin j → ℝ) :
    (Matrix.of fun r i => a i r) *ᵥ k = ∑ i, k i • a i := by
  rw [Matrix.mulVec_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext r
  simp [MulOpposite.smul_eq_mul_unop, smul_eq_mul, mul_comm]

private lemma spanning_iff {n j : ℕ} (a : Fin j → Fin n → ℝ) :
    {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i} = univ ↔
      ∀ x, ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧
        (Matrix.of fun r i => a i r) *ᵥ k = x := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h x
    obtain ⟨k, hk, hx⟩ := h x
    exact ⟨k, hk, (columns_mulVec a k).trans hx.symm⟩
  · intro h x
    obtain ⟨k, hk, hx⟩ := h x
    exact ⟨k, hk, hx.symm.trans (columns_mulVec a k)⟩

private lemma linear_test {n j : ℕ} (a : Fin j → Fin n → ℝ) :
    {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i} = univ ↔
      (Matrix.of fun r i => a i r).rank = n ∧
        ∃ k : Fin j → ℝ, (∀ i, 0 < k i) ∧ (Matrix.of fun r i => a i r) *ᵥ k = 0 := by
  rw [spanning_iff]
  let F := Matrix.of fun r i => a i r
  constructor
  · intro h
    have hsurj : Function.Surjective F.mulVec := fun x =>
      let ⟨k, _, hk⟩ := h x
      ⟨k, hk⟩
    refine ⟨by simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, ?_⟩
    obtain ⟨q, hq, hFq⟩ := h (-(F *ᵥ fun _ => 1))
    refine ⟨(fun _ => 1) + q, ?_, ?_⟩
    · intro i
      change 0 < 1 + q i
      exact add_pos_of_pos_of_nonneg zero_lt_one (hq i)
    · change F *ᵥ ((fun _ => 1) + q) = 0
      rw [Matrix.mulVec_add, hFq, add_neg_cancel]
  · rintro ⟨hrank, k, hk, hFk⟩ x
    have hsurj : Function.Surjective F.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
    obtain ⟨c, hc⟩ := hsurj x
    let t := ∑ i, |c i| / k i
    refine ⟨c + t • k, ?_, ?_⟩
    · intro i
      have hle : |c i| / k i ≤ t := Finset.single_le_sum
        (fun r _ => div_nonneg (abs_nonneg (c r)) (hk r).le) (Finset.mem_univ i)
      have hmul := (div_le_iff₀ (hk i)).mp hle
      change 0 ≤ c i + t * k i
      linarith [neg_abs_le (c i)]
    · change F *ᵥ (c + t • k) = x
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hFk, smul_zero, add_zero]
      exact hc

private lemma dual_test {n j : ℕ} (a : Fin j → Fin n → ℝ) :
    {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i} = univ ↔
      ∀ c : Fin n → ℝ, (∀ i, 0 ≤ a i ⬝ᵥ c) → c = 0 := by
  rw [spanning_iff]
  let F := Matrix.of fun r i => a i r
  have htranspose (c : Fin n → ℝ) (i : Fin j) : (Fᵀ *ᵥ c) i = a i ⬝ᵥ c := rfl
  constructor
  · intro h c hc
    have hnonneg := (Matrix.exists_nonneg_mulVec_eq_iff F (-c)).mp (h (-c)) c
      (fun i => by simpa only [htranspose] using hc i)
    rw [neg_dotProduct] at hnonneg
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => mul_self_nonneg (c i))
  · intro h x
    apply (Matrix.exists_nonneg_mulVec_eq_iff F x).mpr
    intro c hc
    have hz := h c (fun i => by simpa only [← htranspose] using hc i)
    simp [hz]

private lemma generator_count {n j : ℕ} (a : Fin j → Fin n → ℝ) (hn : 0 < n)
    (h : {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i} = univ) :
    n + 1 ≤ j := by
  obtain ⟨hrank, k, hk, hFk⟩ := (linear_test a).mp h
  let F := Matrix.of fun r i => a i r
  have hnj : n ≤ j := hrank ▸ Matrix.rank_le_width F
  by_contra hcount
  have hjn : j = n := by omega
  have hsurj : Function.Surjective F.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
  have hinj : Function.Injective F.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hjn])).mpr hsurj
  have hkzero : k = 0 := hinj (by simpa using hFk)
  have hj : 0 < j := hjn ▸ hn
  have := hk ⟨0, hj⟩
  simp [hkzero] at this

/-- For vectors `a 0, …, a (j - 1)` of `ℝⁿ`, written `Fin n → ℝ`, let `F` be the `n × j` matrix with
columns `a i` and let `pos a = {∑ i, k i • a i | k i ≥ 0 for all i}` be their positive span. Then:

1. (linear test) `pos a = univ` if and only if `F.rank = n` and `F *ᵥ k = 0` for some `k` with every
   `k i > 0`;
2. (dual test) `pos a = univ` if and only if the only `c` with `0 ≤ a i ⬝ᵥ c` for every `i` is
   `c = 0`;
3. (counting) for `n > 0`, if `pos a = univ` then `j ≥ n + 1`, and `n + 1` vectors suffice: for
   every `n > 0`, the vectors `e₁, …, eₙ, -(e₁ + ⋯ + eₙ)` of `ℝⁿ`, in this order, have positive
   span `univ`.

In grasping, a body touched at stationary frictionless point contacts with contact wrenches
`ℱ₁, …, ℱⱼ` admits only the twists `V` with `ℱᵢ ⬝ᵥ V ≥ 0` to first order, and is in first-order
form closure when only `V = 0` is admitted. By item 2 this means that the contact wrenches have
positive span the whole wrench space, `ℝ³` for planar and `ℝ⁶` for spatial bodies, and by item 3
at least `4` contacts are needed for a planar body and `7` for a spatial one.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Chapter 12: Definition 12.1 and fact 2 (pp. 462–463) and Section 12.1.7
(first-order form closure). -/
public theorem positiveSpan_formClosure :
    let pos : (n j : ℕ) → (Fin j → Fin n → ℝ) → Set (Fin n → ℝ) := fun n j a =>
      {x | ∃ k : Fin j → ℝ, (∀ i, 0 ≤ k i) ∧ x = ∑ i, k i • a i}
    (∀ (n j : ℕ) (a : Fin j → Fin n → ℝ),
      (pos n j a = univ ↔
        (Matrix.of fun r i => a i r).rank = n ∧ ∃ k : Fin j → ℝ, (∀ i, 0 < k i) ∧
          (Matrix.of fun r i => a i r) *ᵥ k = 0) ∧
      (pos n j a = univ ↔ ∀ c : Fin n → ℝ, (∀ i, 0 ≤ a i ⬝ᵥ c) → c = 0) ∧
      (0 < n → pos n j a = univ → n + 1 ≤ j)) ∧
    ∀ n : ℕ, 0 < n →
      pos n (n + 1) (fun i => if h : (i : ℕ) < n then Pi.single ⟨i, h⟩ 1 else fun _ => -1) = univ
    := by
  dsimp only
  refine ⟨fun _ _ a => ⟨linear_test a, dual_test a, generator_count a⟩, ?_⟩
  intro n _
  apply (dual_test _).mpr
  intro c hc
  have hcoord (r : Fin n) : 0 ≤ c r := by
    have h := hc r.castSucc
    simpa [r.isLt, single_one_dotProduct] using h
  have hlast := hc (Fin.last n)
  have hsum : ∑ r, c r = 0 := by
    have hneg : 0 ≤ -(∑ r, c r) := by
      simpa [dotProduct, Finset.sum_neg_distrib] using hlast
    exact le_antisymm (by linarith) (Finset.sum_nonneg fun r _ => hcoord r)
  ext r
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hcoord r)).mp hsum r
    (Finset.mem_univ r)

end MathlibExt.Physics
