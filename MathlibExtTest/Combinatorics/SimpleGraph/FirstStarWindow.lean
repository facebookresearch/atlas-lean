/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.FirstStarWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Centered wedges, isolated wedges, and matchings on five vertices -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset unitInterval
open MathlibExt.Combinatorics.FirstStarWindow
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.FirstStarWindow

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw (fun _ : Pair 5 ↦ half)
private lemma means : (∫ w, (stars 2 w : ℝ) ∂μ) = 15 / 2 ∧
    (∫ w, (isolated 2 w : ℝ) ∂μ) = 15 / 256 := by
  have h := factorial_moments 5 2 1 (by decide) half
  norm_num [prod_range_succ, intensity, half, Nat.choose, Nat.descFactorial_one] at h
  refine ⟨?_, h⟩; rw [mean_stars]; norm_num [half, Nat.choose]

-- There is no room for two disjoint three-vertex components. The second falling
-- factorial moment is zero, so the first moment is exactly the probability of one.
example : μ.real {w | isolated 2 w = 0} = 241 / 256 := by
  classical
  let X (w : Pair 5 → Bool) := isolated 2 w
  let A := {w | X w = 0}; let Z := A.indicator (1 : (Pair 5 → Bool) → ℝ)
  let Q (w) := ((X w).descFactorial 2 : ℝ)
  have m : (∫ w, (X w : ℝ) ∂μ) = 15 / 256 := means.2
  have q : (∫ w, Q w ∂μ) = 0 := by
    have h := factorial_moments 5 2 2 (by decide) half
    norm_num [Q, X, intensity, half, prod_range_succ, Nat.choose] at h ⊢; exact h
  have z : (∫ w, Z w ∂μ) = μ.real A := integral_indicator_one (Set.toFinite A).measurableSet
  have bounds (w) : 1 - (X w : ℝ) ≤ Z w ∧ Z w ≤ 1 - (X w : ℝ) + Q w := by
    cases h : X w with
    | zero => simp [Z, A, Q, h]
    | succ k =>
      simp [Z, A, Q, h, Nat.descFactorial_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  have l := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite (fun w ↦ (bounds w).1)
  have u := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite (fun w ↦ (bounds w).2)
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, m, z] at l
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul, m, q, z] at u
  change μ.real A = _; linarith

-- No centered wedge means a matching. Of the 1024 assignments exactly 26 qualify:
-- the empty matching, ten single edges, and fifteen two-edge matchings.
private def bits (s : Finset (Pair 5)) (e : Pair 5) := decide (e ∈ s)
private def nbr (w : Pair 5 → Bool) (i : Fin 5) :=
  univ.filter fun j ↦ (if h : i ≠ j then w ⟨{i, j}, card_pair h⟩ else false) = true
private def good := (univ : Finset (Pair 5)).powerset.filter fun s ↦
  (univ.filter fun i : Fin 5 ↦ 2 ≤ (nbr (bits s) i).card).card = 0
private lemma card_good : good.card = 26 := by decide +kernel
open scoped Classical in
private lemma degree (w : Pair 5 → Bool) (i : Fin 5) : (nbr w i).card = (pairGraph w).degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext j
  rw [SimpleGraph.mem_neighborFinset]
  by_cases ne : i = j
  · subst j; simp [nbr]
  · simp [nbr, pairGraph, ne]
open scoped Classical in
example : μ.real {w | (pairGraph w).maxDegree < 2} = 13 / 512 := by
  classical
  have test (s) : s ∈ good ↔ (pairGraph (bits s)).maxDegree < 2 := by
    simp only [good, mem_filter, mem_powerset, subset_univ, true_and, card_eq_zero,
      filter_eq_empty_iff, mem_univ, true_implies, degree, not_le]
    obtain ⟨v, hv⟩ := (pairGraph (bits s)).exists_maximal_degree_vertex
    exact ⟨fun h ↦ hv ▸ @h v, fun h i ↦ ((pairGraph _).degree_le_maxDegree i).trans_lt h⟩
  have eq : {w : Pair 5 → Bool | (pairGraph w).maxDegree < 2} = (↑(good.image bits) : Set _) := by
    ext w; constructor
    · intro h; let s := univ.filter fun e ↦ w e = true
      have e : bits s = w := by funext i; cases h : w i <;> simp [bits, s, h]
      exact mem_image.mpr ⟨s, (test _).mpr (e ▸ h), e⟩
    · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.mp h; exact (test s).mp hs
  have inj : Function.Injective bits := by
    intro a b h; ext i; have e := congrFun h i; simpa [bits] using e
  have atom (w : Pair 5 → Bool) : μ.real {w} = 1 / 1024 := by
    rw [randomSubsetLaw_real_singleton]
    have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
    simp only [e, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [eq, ← sum_measureReal_singleton]; simp [atom, card_image_of_injective _ inj, card_good]
  norm_num

-- Nontrivial degree-one sequence: even and odd masses behave differently.
example : ∃ p : ℕ → I,
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | high 1 w = 2})
      atTop (𝓝 (Real.exp (-(1 / 2)) / 2)) ∧
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | high 1 w = 3})
      atTop (𝓝 0) := by
  let p (n : ℕ) : I := ⟨1 / (n + 1 : ℝ)^2, by positivity, by
    apply (div_le_one (by positivity)).mpr; nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have t := tendsto_natCast_div_add_atTop (1 : ℝ)
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)^2 * (p n : ℝ)) atTop (𝓝 1) := by
    simpa [p, div_pow, div_eq_mul_inv, mul_pow, inv_pow] using t.pow 2
  have e := degree_one_law p 1 h 1 (fun _ ↦ high 1) (by simp)
  norm_num [Nat.factorial] at e ⊢; exact ⟨p, by simpa [div_eq_mul_inv] using e⟩


-- A positive-intensity two-star sequence: three vertices are exposed per wedge,
-- but just two independent edges are prescribed. The limiting void mass is exp(-1/2).
open scoped Classical in
example : ∃ p : ℕ → I,
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | (pairGraph w).maxDegree < 2})
      atTop (𝓝 (Real.exp (-(1 / 2)))) ∧
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | isolated 2 w = 1})
      atTop (𝓝 (Real.exp (-(1 / 2)) / 2)) := by
  let q (n : ℕ) := 1 / (n + 1 : ℝ)
  have bounds (n : ℕ) : q n ∈ Set.Icc 0 1 := by
    refine ⟨by dsimp [q]; positivity, ?_⟩; apply (div_le_one (by positivity)).mpr; simp
  let p (n : ℕ) : I := ⟨Real.sqrt ((q n)^3), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
    (pow_le_one₀ (bounds n).1 (bounds n).2)⟩
  have sq (n) : (p n : ℝ)^2 = (q n)^3 := Real.sq_sqrt (pow_nonneg (bounds n).1 _)
  have sc : Tendsto (fun n : ℕ ↦ (n : ℝ)^3 * (p n : ℝ)^2) atTop (𝓝 1) := by
    simp_rw [sq]; simpa [q, mul_pow, div_pow, div_eq_mul_inv, inv_pow] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 3
  refine ⟨p, ?_, ?_⟩
  · simpa [Nat.factorial] using max_degree_window p 2 (by decide) 1 sc
  · have h := (first_star_laws p 2 (by decide) 1 sc 1).1
    norm_num [Nat.factorial] at h ⊢; simpa [div_eq_mul_inv] using h

end MathlibExtTest.FirstStarWindow
