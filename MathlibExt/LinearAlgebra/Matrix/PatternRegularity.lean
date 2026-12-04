/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Regularity under perturbations with prescribed support

The row closure starts at the zero rows of a pattern matrix. Each step adds rows whose
allowed perturbation coordinates vanish on the common kernel of the rows already in the
closure. All perturbations supported in the pattern preserve nonsingularity exactly when the
original matrix is nonsingular and the closure contains every row. Because the criterion depends
only on which entries vanish, the nonnegativity assumption of the source is not needed.

Based on this repository's formalization of David Hartman and Milan Hladík's paper
*Regularity radius: properties, approximation and a not a priori exponential algorithm*,
Electron. J. Linear Algebra 33 (2018), 122–136, Theorem 3.2 (arXiv:1806.09988v1), in
`FormalizedPapers/LinearAlgebra/HartmanHladik2018/RegularityRadius/Finiteness.lean`.
The producer of the supplied legacy formalization is unknown.
-/

@[expose] public noncomputable section

namespace Matrix

open scoped Matrix

/-- One elimination step: add every row `i` all of whose `Δ`-support coordinates
vanish on `P = {x : (A x)_k = 0, k ∈ I}`. -/
def regularityClosureStep {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) (I : Finset n) : Finset n := by
  classical
  exact I ∪ Finset.univ.filter fun i => ∀ x : n → ℝ,
    (∀ k ∈ I, (A *ᵥ x) k = 0) → ∀ j, Δ i j ≠ 0 → x j = 0

/-- The row set obtained by starting at the zero rows of `Δ` and applying
`regularityClosureStep A Δ` once for each row. -/
def regularityClosure {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) : Finset n :=
  (regularityClosureStep A Δ)^[Fintype.card n]
    (by classical exact Finset.univ.filter fun i => ∀ j, Δ i j = 0)

/-- `r(A, Δ) = ∞` (Definition (1.2)): every `A + E` with `|E| ≤ δ Δ`, `δ ≥ 0`, is nonsingular. -/
private def unboundedRegularityRadius {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → ∀ E : Matrix n n ℝ,
    (∀ i j, |E i j| ≤ δ * Δ i j) → IsUnit (A + E).det

/-- A row belongs to the next closure step if it is already selected or if every vector
annihilated by the selected rows vanishes on its perturbation support. -/
theorem mem_regularityClosureStep {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) (I : Finset n) (i : n) :
    i ∈ regularityClosureStep A Δ I ↔
      i ∈ I ∨ ∀ x : n → ℝ, (∀ k ∈ I, (A *ᵥ x) k = 0) → ∀ j, Δ i j ≠ 0 → x j = 0 := by
  classical
  simp only [regularityClosureStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem regularityClosureStep_mono {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) : Monotone (regularityClosureStep A Δ) := by
  intro I J h i hi
  rw [mem_regularityClosureStep] at hi ⊢
  exact hi.imp (fun hi => h hi) (fun hv x hx => hv x fun k hk => hx k (h hk))

private theorem subset_regularityClosureStep {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) (I : Finset n) : I ⊆ regularityClosureStep A Δ I :=
  fun i hi => (mem_regularityClosureStep A Δ I i).2 (Or.inl hi)

private theorem regularityClosure_fixed {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) :
    regularityClosureStep A Δ (regularityClosure A Δ) = regularityClosure A Δ := by
  classical
  let step := regularityClosureStep A Δ
  let I₀ := Finset.univ.filter fun i => ∀ j, Δ i j = 0
  let rows (m : ℕ) := step^[m] I₀
  have hrows (m : ℕ) : rows (m + 1) = step (rows m) := Function.iterate_succ_apply' ..
  have hmono := (regularityClosureStep_mono A Δ).monotone_iterate_of_le_map
    (subset_regularityClosureStep A Δ I₀)
  have heq (m : ℕ) (h : (rows m).card = (rows (m + 1)).card) :
      rows m = rows (m + 1) :=
    Finset.eq_of_subset_of_card_le (hmono (Nat.le_succ m)) h.ge
  have hcard := Nat.stabilises_of_monotone (f := fun m => (rows m).card)
    (fun _ _ h => Finset.card_le_card (hmono h)) (fun m => Finset.card_le_univ (rows m))
    (fun m h => by
      rw [hrows m, hrows (m + 1)]
      exact congrArg (fun s => (step s).card) (heq m h))
    (Nat.le_succ (Fintype.card n))
  change step (rows (Fintype.card n)) = rows (Fintype.card n)
  rw [← hrows]
  exact (heq _ hcard.symm).symm

/-- The row closure is the least set containing every zero row and closed under
`regularityClosureStep A Δ`. -/
theorem regularityClosure_isLeast {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) :
    IsLeast {J : Finset n | (∀ i, (∀ j, Δ i j = 0) → i ∈ J) ∧
      regularityClosureStep A Δ J ⊆ J} (regularityClosure A Δ) := by
  classical
  let I₀ := Finset.univ.filter fun i => ∀ j, Δ i j = 0
  have hmono := regularityClosureStep_mono A Δ
  have hiter := hmono.monotone_iterate_of_le_map (subset_regularityClosureStep A Δ I₀)
  refine ⟨⟨fun i hi => hiter (Nat.zero_le (Fintype.card n)) (by simp [I₀, hi]),
    (regularityClosure_fixed A Δ).le⟩, ?_⟩
  rintro J ⟨hJ₀, hJ⟩
  have hbound (m : ℕ) : (regularityClosureStep A Δ)^[m] I₀ ⊆ J := by
    induction m with
    | zero => exact fun i hi => hJ₀ i (Finset.mem_filter.mp hi).2
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (hmono ih).trans hJ
  exact hbound _

private lemma generic_nonzero_vector {n : Type*} [Fintype n]
    (A Δ : Matrix n n ℝ) (I s : Finset n)
    (hlocal : ∀ i ∈ s, ∃ v : n → ℝ,
      (∀ k ∈ I, (A *ᵥ v) k = 0) ∧ ∃ j, Δ i j ≠ 0 ∧ v j ≠ 0) :
    ∃ x : n → ℝ, (∀ k ∈ I, (A *ᵥ x) k = 0) ∧
      ∀ i ∈ s, ∃ j, Δ i j ≠ 0 ∧ x j ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_, ?_⟩
      · intro k hk
        simp
      · simp
  | @insert a s ha ih =>
      have hlocal_s : ∀ i ∈ s, ∃ v : n → ℝ,
          (∀ k ∈ I, (A *ᵥ v) k = 0) ∧ ∃ j, Δ i j ≠ 0 ∧ v j ≠ 0 := by
        intro i hi
        exact hlocal i (Finset.mem_insert_of_mem hi)
      obtain ⟨x, hxker, hxrows⟩ := ih hlocal_s
      obtain ⟨v, hvker, j, hΔaj, hvj⟩ := hlocal a (Finset.mem_insert_self a s)
      let c : (i : n) → i ∈ s → n := fun i hi => Classical.choose (hxrows i hi)
      let B : Finset ℝ :=
        (Finset.image (fun i : s => if v (c i i.property) = 0 then 0 else
          -(x (c i i.property) / v (c i i.property))) s.attach) ∪ {-(x j / v j)}
      obtain ⟨t, ht⟩ := B.exists_notMem
      let y : n → ℝ := x + t • v
      refine ⟨y, ?_, ?_⟩
      · intro k hk
        simp [y, Matrix.mulVec_add, Matrix.mulVec_smul, hxker k hk, hvker k hk]
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · refine ⟨j, hΔaj, ?_⟩
          intro hy
          have ht' : t ≠ -(x j / v j) := by
            intro h
            apply ht
            simp [B, h]
          apply ht'
          apply (mul_right_cancel₀ hvj)
          have hy' : x j + t * v j = 0 := by simpa [y] using hy
          have htv : t * v j = -x j := by linarith
          simpa [div_mul_cancel₀ _ hvj] using htv
        · let q : n := c i hi
          have hq := Classical.choose_spec (hxrows i hi)
          refine ⟨q, hq.1, ?_⟩
          by_cases hvq : v q = 0
          · simpa [y, q, hvq] using hq.2
          · have ht' : t ≠ -(x q / v q) := by
              intro h
              apply ht
              apply Finset.mem_union_left
              apply Finset.mem_image.mpr
              exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, by simp [q, c, hvq, h]⟩
            intro hy
            apply ht'
            apply (mul_right_cancel₀ hvq)
            have hy' : x q + t * v q = 0 := by simpa [y] using hy
            have htv : t * v q = -x q := by linarith
            simpa [div_mul_cancel₀ _ hvq] using htv

private lemma finite_bound {n : Type*} [Finite n] (f : n → ℝ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ i, f i ≤ δ := by
  classical
  cases nonempty_fintype n
  let δ : ℝ := ∑ i, max 0 (f i)
  refine ⟨δ, Finset.sum_nonneg fun i hi => le_max_left _ _, ?_⟩
  intro i
  exact le_trans (le_max_right 0 (f i))
    (Finset.single_le_sum (fun j hj => le_max_left _ _) (Finset.mem_univ i))

private lemma zero_coordinate_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ E : Matrix n n ℝ) (δ : ℝ)
    (hE : ∀ i j, |E i j| ≤ δ * Δ i j)
    (x : n → ℝ) (hxzero : (A + E) *ᵥ x = 0) :
    let I0 : Finset n := by classical exact Finset.univ.filter fun i => ∀ j, Δ i j = 0
    ∀ m i, i ∈ (regularityClosureStep A Δ)^[m] I0 → ∀ j, Δ i j ≠ 0 → x j = 0 := by
  classical
  dsimp only
  intro m
  induction m with
  | zero =>
      intro i hi j hij
      simp only [Function.iterate_zero_apply, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      exact False.elim (hij (hi j))
  | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      by_cases hiPrev : i ∈ (regularityClosureStep A Δ)^[m]
          (by classical exact Finset.univ.filter fun i => ∀ j, Δ i j = 0)
      · exact ih i hiPrev
      · have hprop : ∀ z : n → ℝ,
            (∀ k ∈ (regularityClosureStep A Δ)^[m]
              (by classical exact Finset.univ.filter fun i => ∀ j, Δ i j = 0), (A *ᵥ z) k = 0) →
            ∀ j, Δ i j ≠ 0 → z j = 0 := by
          have hi' : i ∈ Finset.univ.filter (fun i => ∀ z : n → ℝ,
              (∀ k ∈ (regularityClosureStep A Δ)^[m]
                (by classical exact Finset.univ.filter fun i => ∀ j, Δ i j = 0), (A *ᵥ z) k = 0) →
              ∀ j, Δ i j ≠ 0 → z j = 0) := by
            rcases Finset.mem_union.mp hi with hi | hi
            · exact False.elim (hiPrev hi)
            · exact hi
          simpa using hi'
        apply hprop x
        intro k hk
        have hEk : (E *ᵥ x) k = 0 := by
          rw [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero
          intro j hj
          by_cases hΔkj : Δ k j = 0
          · have hE0 : E k j = 0 := by
              have hb := hE k j
              rw [hΔkj, mul_zero] at hb
              exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
            simp [hE0]
          · have hxj : x j = 0 := ih k hk j hΔkj
            simp [hxj]
        have hz := congrFun hxzero k
        simpa [Matrix.add_mulVec, hEk] using hz

/-- Proof of **Theorem 3.2** (Hartman–Hladík): for an entrywise nonnegative mask `Δ`,
`r(A, Δ) = ∞` iff `A` is nonsingular and the elimination procedure reaches every row. -/
private theorem unboundedRegularityRadius_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) (hΔ : ∀ i j, 0 ≤ Δ i j) :
    unboundedRegularityRadius A Δ ↔ IsUnit A.det ∧ regularityClosure A Δ = Finset.univ := by
  classical
  let I0 : Finset n := Finset.univ.filter fun i => ∀ j, Δ i j = 0
  let step : Finset n → Finset n := regularityClosureStep A Δ
  change (∀ δ : ℝ, 0 ≤ δ → ∀ E : Matrix n n ℝ,
    (∀ i j, |E i j| ≤ δ * Δ i j) → IsUnit (A + E).det) ↔ _
  change _ ↔ IsUnit A.det ∧ step^[Fintype.card n] I0 = Finset.univ
  let I := step^[Fintype.card n] I0
  have hI_fix : step I = I := regularityClosure_fixed A Δ
  constructor
  · intro hunb
    refine ⟨?_, ?_⟩
    · have h := hunb 0 (le_rfl) 0 (by simp)
      simpa using h
    · by_contra hIne
      have hproper : I ⊂ Finset.univ :=
        (Finset.ssubset_iff_subset_ne).2 ⟨Finset.subset_univ I, hIne⟩
      obtain ⟨i, -, hiI⟩ := Finset.exists_of_ssubset hproper
      have hlocal : ∀ k ∈ Finset.univ \ I, ∃ v : n → ℝ,
          (∀ q ∈ I, (A *ᵥ v) q = 0) ∧ ∃ j, Δ k j ≠ 0 ∧ v j ≠ 0 := by
        intro k hk
        have hkI : k ∉ I := by simpa using hk
        have hkStep : k ∉ step I := by simpa only [hI_fix] using hkI
        have hkFilter : k ∉ Finset.univ.filter (fun k => ∀ v : n → ℝ,
            (∀ q ∈ I, (A *ᵥ v) q = 0) → ∀ j, Δ k j ≠ 0 → v j = 0) := by
          intro h
          apply hkStep
          change k ∈ I ∪ Finset.univ.filter (fun k => ∀ v : n → ℝ,
            (∀ q ∈ I, (A *ᵥ v) q = 0) → ∀ j, Δ k j ≠ 0 → v j = 0)
          exact Finset.mem_union_right I h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hkFilter
        obtain ⟨v, hv⟩ := hkFilter
        push Not at hv
        rcases hv with ⟨hvker, j, hΔkj, hvj⟩
        exact ⟨v, hvker, j, hΔkj, hvj⟩
      obtain ⟨x, hxker, hxrows⟩ := generic_nonzero_vector A Δ I (Finset.univ \ I) hlocal
      have hxne : x ≠ 0 := by
        obtain ⟨j, hΔij, hxj⟩ := hxrows i (by simp [hiI])
        intro hx
        exact hxj (congrFun hx j)
      let c : n → n := fun k => if hk : k ∈ Finset.univ \ I then
        Classical.choose (hxrows k hk) else i
      have hc (k : n) (hk : k ∈ Finset.univ \ I) : Δ k (c k) ≠ 0 ∧ x (c k) ≠ 0 := by
        dsimp [c]
        rw [dite_eq_left hk]
        exact Classical.choose_spec (hxrows k hk)
      let E : Matrix n n ℝ := fun k j =>
        if k ∈ Finset.univ \ I then
          if j = c k then -((A *ᵥ x) k / x (c k)) else 0
        else 0
      let ratio : n → ℝ := fun k =>
        if k ∈ Finset.univ \ I then
          |(A *ᵥ x) k / x (c k)| / Δ k (c k)
        else 0
      obtain ⟨δ, hδ, hbound⟩ := finite_bound ratio
      have hE : ∀ k j, |E k j| ≤ δ * Δ k j := by
        intro k j
        by_cases hk : k ∈ Finset.univ \ I
        · by_cases hj : j = c k
          · subst j
            have hck := hc k hk
            have hΔpos : 0 < Δ k (c k) := lt_of_le_of_ne (hΔ _ _) hck.1.symm
            have hr : |(A *ᵥ x) k / x (c k)| / Δ k (c k) ≤ δ := by
              simpa only [ratio, ite_eq_left hk] using hbound k
            have hm := mul_le_mul_of_nonneg_right hr (le_of_lt hΔpos)
            have hm' : |(A *ᵥ x) k / x (c k)| ≤ δ * Δ k (c k) := by
              simpa only [div_mul_cancel₀ _ hck.1] using hm
            change |if k ∈ Finset.univ \ I then
              (if c k = c k then -((A *ᵥ x) k / x (c k)) else 0) else 0| ≤ _
            rw [ite_eq_left hk, ite_eq_left rfl, abs_neg]
            exact hm'
          · change |if k ∈ Finset.univ \ I then
              (if j = c k then -((A *ᵥ x) k / x (c k)) else 0) else 0| ≤ _
            simp [hk, hj, mul_nonneg hδ (hΔ k j)]
        · change |if k ∈ Finset.univ \ I then
              (if j = c k then -((A *ᵥ x) k / x (c k)) else 0) else 0| ≤ _
          simp [hk, mul_nonneg hδ (hΔ k j)]
      have hxzero : (A + E) *ᵥ x = 0 := by
        funext k
        by_cases hk : k ∈ I
        · have hknot : k ∉ Finset.univ \ I := by simp [hk]
          have hEk : (E *ᵥ x) k = 0 := by
            rw [Matrix.mulVec, dotProduct]
            apply Finset.sum_eq_zero
            intro j hj
            change (if k ∈ Finset.univ \ I then
              (if j = c k then -((A *ᵥ x) k / x (c k)) else 0) else 0) * x j = 0
            simp [hknot]
          simp [Matrix.add_mulVec, hEk, hxker k hk]
        · have hk' : k ∈ Finset.univ \ I := by simp [hk]
          have hck := hc k hk'
          rw [Matrix.add_mulVec]
          simp only [Pi.add_apply]
          have hsum : (E *ᵥ x) k = -(A *ᵥ x) k := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (c k)]
            · simp [E, hk, div_mul_cancel₀ _ hck.2]
            · intro b hb hbc
              simp [E, hk, hbc]
            · simp
          rw [hsum]
          simp
      have hdet : (A + E).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hxne, hxzero⟩
      exact (isUnit_iff_ne_zero.mp (hunb δ hδ E hE)) hdet
  · rintro ⟨hAunit, hfull⟩ δ hδ E hE
    have hIeq : I = Finset.univ := by simpa [I] using hfull
    have hzero : (A + E).det ≠ 0 := by
      intro hdet
      obtain ⟨x, hxne, hxzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hinv := zero_coordinate_invariant A Δ E δ hE x hxzero
      have hAxzero : A *ᵥ x = 0 := by
        funext j
        have hjI : j ∈ I := by rw [hIeq]; simp
        have hEj : (E *ᵥ x) j = 0 := by
          rw [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero
          intro k hk
          by_cases hΔjk : Δ j k = 0
          · have hE0 : E j k = 0 := by
              have hb := hE j k
              rw [hΔjk, mul_zero] at hb
              exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
            simp [hE0]
          · have hxk : x k = 0 := by
              apply hinv (Fintype.card n) j
              · simpa [I, step, I0] using hjI
              · exact hΔjk
            simp [hxk]
        have hz := congrFun hxzero j
        simpa [Matrix.add_mulVec, hEj] using hz
      have hAis : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hAunit
      have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hAis
      exact hxne (hinj (by simp [hAxzero]))
    exact (isUnit_iff_ne_zero).2 hzero

private theorem unboundedRegularityRadius_iff_support {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) (hΔ : ∀ i j, 0 ≤ Δ i j) :
    unboundedRegularityRadius A Δ ↔
      ∀ E : Matrix n n ℝ, (∀ i j, Δ i j = 0 → E i j = 0) → IsUnit (A + E).det := by
  constructor
  · intro h E hE
    let ratio (p : n × n) := |E p.1 p.2| / Δ p.1 p.2
    obtain ⟨δ, hδ, hbound⟩ := finite_bound ratio
    refine h δ hδ E fun i j => ?_
    by_cases h0 : Δ i j = 0
    · simp [hE i j h0, h0]
    · exact (div_le_iff₀ (lt_of_le_of_ne (hΔ i j) (Ne.symm h0))).mp (hbound (i, j))
  · intro h δ _ E hE
    refine h E fun i j h0 => ?_
    have hb := hE i j
    rw [h0, mul_zero] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))

/-- Every perturbation supported on the nonzero entries of `Δ` preserves nonsingularity
if and only if `A` is nonsingular and the row closure reaches every row. -/
theorem patternRegular_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A Δ : Matrix n n ℝ) :
    (∀ E : Matrix n n ℝ, (∀ i j, Δ i j = 0 → E i j = 0) → IsUnit (A + E).det) ↔
      IsUnit A.det ∧ regularityClosure A Δ = Finset.univ := by
  let Δabs : Matrix n n ℝ := Matrix.of fun i j => |Δ i j|
  have hstep : regularityClosureStep A Δabs = regularityClosureStep A Δ := by
    funext I
    ext i
    simp only [mem_regularityClosureStep, Δabs, Matrix.of_apply, ne_eq, abs_eq_zero]
  have hclosure : regularityClosure A Δabs = regularityClosure A Δ := by
    classical
    unfold regularityClosure
    rw [hstep]
    simp only [Δabs, Matrix.of_apply, abs_eq_zero]
  have hnonneg (i j : n) : 0 ≤ Δabs i j := abs_nonneg _
  have habs := (unboundedRegularityRadius_iff_support A Δabs hnonneg).symm.trans
    (unboundedRegularityRadius_iff A Δabs hnonneg)
  rw [hclosure] at habs
  simpa only [Δabs, Matrix.of_apply, abs_eq_zero] using habs

end Matrix
