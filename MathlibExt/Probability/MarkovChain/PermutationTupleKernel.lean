/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.Probability.TotalVariationDistance

import MathlibExt.Probability.PoincareMixing
import Mathlib.Tactic.Linarith

/-!
# Mixing of random permutations on injections

A permutation of `α` acts on injections `T ↪ α` by postcomposition. Every probability law on
permutations induces a doubly stochastic kernel, so the uniform law on the injections is stationary.
For `t ≥ 1`, a one-step statistical distance bound of `δ` gives the bound `(2 * δ)^t / 2`
after `t` independent steps. The laws may vary from step to step. On a finite type with measurable
singletons, the measure distance `TotalVariationDistance.totalVariationDist` agrees with
`MarkovMixing.tvDist`, the real half-ℓ₁ distance between probability rows.

Lists are ordered by sampling time: the first listed permutation acts first. Accordingly,
matrices act on row vectors on the right, and the leftmost matrix represents the first step.

## References

* Y. Arbitman, M. Naor, G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations with a
  Succinct Representation*, FOCS 2010, full version (arXiv:0912.5424v3), §5.3, Theorem 5.6.
* E. Kaplan, M. Naor, O. Reingold, *Derandomized constructions of k-wise (almost) independent
  permutations*, Algorithmica 55 (2009), ECCC TR06-002, Theorem 3.8.
-/

public section

open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory MathlibExt.Probability.MarkovMixing
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability.PermutationTupleKernel

variable {T α : Type*}

/-- Postcomposition by a permutation is a bijection of the type of injections. -/
def act (σ : Equiv.Perm α) : (T ↪ α) ≃ (T ↪ α) where
  toFun e := e.trans σ.toEmbedding
  invFun e := e.trans σ.symm.toEmbedding
  left_inv e := by ext i; exact σ.symm_apply_apply (e i)
  right_inv e := by ext i; exact σ.apply_symm_apply (e i)

@[simp] theorem act_apply (σ : Equiv.Perm α) (e : T ↪ α) (i : T) :
    act σ e i = σ (e i) := by
  unfold act
  rfl

@[simp] theorem act_refl (e : T ↪ α) : act (Equiv.refl α) e = e := by
  ext i
  rfl

/-- Acting by `σ.trans τ` means first acting by `σ`, then by `τ`. -/
@[simp] theorem act_trans (σ τ : Equiv.Perm α) (e : T ↪ α) :
    act (σ.trans τ) e = act τ (act σ e) := by
  ext i
  rfl

/-- The law of the image of the injection `e` after sampling one permutation from `ρ`. -/
noncomputable def stepLaw (ρ : PMF (Equiv.Perm α)) (e : T ↪ α) : PMF (T ↪ α) :=
  ρ.map fun σ => act σ e

/-- **One-step law as a pushforward.** Map a permutation to its action on the starting injection. -/
theorem stepLaw_eq_map (ρ : PMF (Equiv.Perm α)) (e : T ↪ α) :
    stepLaw ρ e = ρ.map (fun σ => act σ e) := by
  unfold stepLaw
  rfl

/-- A deterministic permutation sends the injection to a point mass at its image. -/
@[simp] theorem stepLaw_pure (σ : Equiv.Perm α) (e : T ↪ α) :
    stepLaw (PMF.pure σ) e = PMF.pure (act σ e) := by
  simp only [stepLaw, PMF.map, PMF.pure_bind, Function.comp_apply]

/-- Sample an ordered list with the product law of the given permutation laws. At each cons,
`bind` uses the same tail law for every value of the head, so the samples are independent. -/
noncomputable def samplePermutations : List (PMF (Equiv.Perm α)) → PMF (List (Equiv.Perm α))
  | [] => PMF.pure []
  | ρ :: ρs => ρ.bind fun σ => (samplePermutations ρs).map (List.cons σ)

@[simp] theorem samplePermutations_nil :
    samplePermutations ([] : List (PMF (Equiv.Perm α))) = PMF.pure [] := by
  simp only [samplePermutations]

/-- The next sample is drawn from `ρ`, independently of the samples from `ρs`. -/
theorem samplePermutations_cons (ρ : PMF (Equiv.Perm α)) (ρs : List (PMF (Equiv.Perm α))) :
    samplePermutations (ρ :: ρs) = ρ.bind fun σ => (samplePermutations ρs).map (List.cons σ) := by
  simp only [samplePermutations]

/-- Compose the samples in chronological order, with the first sample acting first. -/
def composePermutations : List (Equiv.Perm α) → Equiv.Perm α
  | [] => Equiv.refl α
  | σ :: σs => σ.trans (composePermutations σs)

@[simp] theorem composePermutations_nil : composePermutations ([] : List (Equiv.Perm α)) =
    Equiv.refl α := by
  simp only [composePermutations]

@[simp] theorem composePermutations_cons (σ : Equiv.Perm α) (σs : List (Equiv.Perm α)) :
    composePermutations (σ :: σs) = σ.trans (composePermutations σs) := by
  simp only [composePermutations]

/-- The law obtained by composing a list of independent permutation samples, then applying
that permutation to `e`. -/
noncomputable def composedLaw (ρs : List (PMF (Equiv.Perm α))) (e : T ↪ α) : PMF (T ↪ α) :=
  (samplePermutations ρs).map fun σs => act (composePermutations σs) e

/-- **Independent composition as a pushforward.** Sample a list from the product law, compose
in chronological order, and postcompose the starting injection. -/
theorem composedLaw_eq_map (ρs : List (PMF (Equiv.Perm α))) (e : T ↪ α) :
    composedLaw ρs e = (samplePermutations ρs).map (fun σs => act (composePermutations σs) e) := by
  unfold composedLaw
  rfl

@[simp] theorem composedLaw_nil (e : T ↪ α) : composedLaw [] e = PMF.pure e := by
  simp only [composedLaw, samplePermutations_nil, PMF.map, PMF.pure_bind, Function.comp_apply,
    composePermutations_nil, act_refl]

/-- The pushforward of the independent product law performs the first transition, then
runs the remaining transitions from the updated injection. -/
theorem composedLaw_cons (ρ : PMF (Equiv.Perm α)) (ρs : List (PMF (Equiv.Perm α)))
    (e : T ↪ α) : composedLaw (ρ :: ρs) e = (stepLaw ρ e).bind (composedLaw ρs) := by
  simp only [composedLaw, samplePermutations_cons, stepLaw, PMF.map, PMF.bind_bind,
    Function.comp_def, PMF.pure_bind, composePermutations_cons, act_trans]

/-- The real row-stochastic matrix induced by `ρ`, with starting states indexing rows. -/
noncomputable def kernel (ρ : PMF (Equiv.Perm α)) : Matrix (T ↪ α) (T ↪ α) ℝ :=
  fun e f => (stepLaw ρ e f).toReal

/-- An entry of the kernel is the real mass of its one-step pushforward law. -/
theorem kernel_apply (ρ : PMF (Equiv.Perm α)) (e f : T ↪ α) :
    kernel ρ e f = (stepLaw ρ e f).toReal := by
  unfold kernel
  rfl

/-- The uniform probability row vector, in real coordinates. A starting injection already
witnesses nonemptiness; for finite `T` and `α` such an injection exists when `|T| ≤ |α|`. -/
noncomputable def uniformRow [Fintype (T ↪ α)] [Nonempty (T ↪ α)] : (T ↪ α) → ℝ :=
  fun e => (PMF.uniformFintype (T ↪ α) e).toReal

/-- Every injection has the same uniform mass, the reciprocal of the number of injections. -/
theorem uniformRow_apply [Fintype (T ↪ α)] [Nonempty (T ↪ α)] (e : T ↪ α) :
    uniformRow e = (Fintype.card (T ↪ α) : ℝ)⁻¹ := by
  simp [uniformRow]

private theorem sum_mass {S : Type*} [Fintype S] (p : PMF S) : ∑ s, (p s).toReal = 1 := by
  have hsum : (∑' s : S, p s) = 1 := p.tsum_coe
  rw [tsum_fintype] at hsum
  rw [← ENNReal.toReal_sum (fun s _ => p.apply_ne_top s), hsum, ENNReal.toReal_one]

open Classical in
private theorem toReal_toMeasure_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    (p : PMF S) (s : Set S) (hs : MeasurableSet s) :
    (p.toMeasure s).toReal = ∑ x, if x ∈ s then (p x).toReal else 0 := by
  classical
  let : Fintype s := Fintype.ofFinite _
  rw [p.toMeasure_apply_eq_toOuterMeasure_apply hs, p.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  · intro x _
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, p.apply_ne_top]

/-- **Finite discrete total variation.** For probability mass functions on a finite type with
measurable singletons, the measurable-set supremum for their induced measures equals half the
sum of the absolute differences of their point masses. -/
theorem totalVariationDist_toMeasure_eq_tvDist {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p q : PMF S) :
    totalVariationDist p.toMeasure q.toMeasure =
      tvDist (fun x => (p x).toReal) (fun x => (q x).toReal) := by
  classical
  let d (x : S) : ℝ := (p x).toReal - (q x).toReal
  let D : ℝ := (∑ x, |d x|) / 2
  let value (s : {s : Set S // MeasurableSet s}) : ℝ :=
    |(p.toMeasure s.1).toReal - (q.toMeasure s.1).toReal|
  have hzero : ∑ x, d x = 0 := by
    simp only [d, Finset.sum_sub_distrib, sum_mass, sub_self]
  have hpos : (∑ x, max (d x) 0) = D := by
    have hx (x : S) : max (d x) 0 = (|d x| + d x) / 2 := by
      rcases le_total 0 (d x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; linarith
      · rw [max_eq_right h, abs_of_nonpos h]; linarith
    simp_rw [hx]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hzero, add_zero]
  have hneg : (∑ x, max (-d x) 0) = D := by
    have hx (x : S) : max (-d x) 0 = (|d x| - d x) / 2 := by
      rcases le_total 0 (d x) with h | h
      · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, sub_self, zero_div]
      · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; linarith
    simp_rw [hx]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hzero, sub_zero]
  have hvalue (s : {s : Set S // MeasurableSet s}) :
      value s = |∑ x, if x ∈ s.1 then d x else 0| := by
    unfold value
    rw [toReal_toMeasure_apply p _ s.2, toReal_toMeasure_apply q _ s.2, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ s.1 <;> simp [d, hx]
  have hle (s : {s : Set S // MeasurableSet s}) : value s ≤ D := by
    rw [hvalue, abs_le]
    constructor
    · have h : -(∑ x, if x ∈ s.1 then d x else 0) ≤ D := by
        rw [← Finset.sum_neg_distrib, ← hneg]
        exact Finset.sum_le_sum fun x _ => by
          split
          · exact le_max_left _ _
          · rw [neg_zero]; exact le_max_right _ _
      linarith
    · rw [← hpos]
      exact Finset.sum_le_sum fun x _ => by
        split
        · exact le_max_left _ _
        · exact le_max_right _ _
  let a : {s : Set S // MeasurableSet s} :=
    ⟨{x | 0 ≤ d x}, (Set.toFinite _).measurableSet⟩
  have ha : value a = D := by
    rw [hvalue]
    have h : (∑ x, if x ∈ a.1 then d x else 0) = ∑ x, max (d x) 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if 0 ≤ d x then d x else 0) = max (d x) 0
      by_cases hx : 0 ≤ d x
      · rw [ite_eq_left hx, max_eq_left hx]
      · rw [ite_eq_right hx, max_eq_right (le_of_not_ge hx)]
    rw [h, hpos, abs_of_nonneg]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  rw [tvDist_eq_sum_abs_sub_div_two, totalVariationDist]
  change (⨆ s, value s) = D
  refine le_antisymm (ciSup_le hle) ?_
  rw [← ha]
  exact le_ciSup ⟨D, fun _ ⟨s, hs⟩ => hs ▸ hle s⟩ a

/-- The uniform row is normalized. -/
theorem sum_uniformRow [Fintype (T ↪ α)] [Nonempty (T ↪ α)] :
    ∑ e, uniformRow (T := T) (α := α) e = 1 := sum_mass (PMF.uniformFintype (T ↪ α))

private theorem mass_bind_apply {S U : Type*} [Fintype S] (p : PMF S) (f : S → PMF U) (u : U) :
    ((p.bind f) u).toReal = ∑ s, (p s).toReal * (f s u).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
  · exact fun s _ => ENNReal.mul_ne_top (p.apply_ne_top s) ((f s).apply_ne_top u)

/-- The kernel is stochastic for any probability law on permutations. -/
theorem kernel_mem_rowStochastic [Fintype (T ↪ α)] [DecidableEq (T ↪ α)]
    (ρ : PMF (Equiv.Perm α)) :
    (kernel ρ : Matrix (T ↪ α) (T ↪ α) ℝ) ∈ rowStochastic ℝ (T ↪ α) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun _ _ => ENNReal.toReal_nonneg, fun e => sum_mass (stepLaw ρ e)⟩

/-- The transition probability sums the masses of all permutations sending `e` to `f`. -/
theorem kernel_apply_eq_sum [Fintype (Equiv.Perm α)] (ρ : PMF (Equiv.Perm α)) (e f : T ↪ α) :
    kernel ρ e f = (open scoped Classical in ∑ σ, if f = act σ e then (ρ σ).toReal else 0) := by
  classical
  rw [kernel_apply, stepLaw, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun σ _ => by by_cases h : f = act σ e <;> simp [h]
  · intro σ _
    split <;> simp [ρ.apply_ne_top]

/-- Every column also sums to one: for each fixed permutation, exactly one input injection
maps to the given output. This does not require that the law on permutations is uniform. -/
theorem sum_column_kernel [Fintype (T ↪ α)] [Finite (Equiv.Perm α)]
    (ρ : PMF (Equiv.Perm α)) (f : T ↪ α) : ∑ e, kernel ρ e f = 1 := by
  classical
  let : Fintype (Equiv.Perm α) := Fintype.ofFinite _
  simp only [kernel_apply_eq_sum]
  rw [Finset.sum_comm, ← sum_mass ρ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h (e : T ↪ α) : f = act σ e ↔ (act σ).symm f = e := by
    constructor
    · intro he
      simpa using congrArg (act σ).symm he
    · intro he
      simpa using congrArg (act σ) he
  simp [h]

/-- The normalized uniform distribution on injections is stationary for every permutation law. -/
theorem uniformRow_vecMul_kernel [Fintype (T ↪ α)] [Nonempty (T ↪ α)]
    [Finite (Equiv.Perm α)] (ρ : PMF (Equiv.Perm α)) :
    uniformRow ᵥ* kernel ρ = (uniformRow : (T ↪ α) → ℝ) := by
  funext f
  simp only [vecMul, dotProduct, uniformRow_apply, ← Finset.mul_sum, sum_column_kernel, mul_one]

variable [Fintype (T ↪ α)]

section Matrix

variable [DecidableEq (T ↪ α)]

/-- The transition matrix for independent steps, multiplying the kernels in chronological order. -/
noncomputable def orderedKernel : List (PMF (Equiv.Perm α)) → Matrix (T ↪ α) (T ↪ α) ℝ
  | [] => 1
  | ρ :: ρs => kernel ρ * orderedKernel ρs

@[simp] theorem orderedKernel_nil : orderedKernel (T := T) ([] : List (PMF (Equiv.Perm α))) =
    1 := by
  simp only [orderedKernel]

@[simp] theorem orderedKernel_cons (ρ : PMF (Equiv.Perm α)) (ρs : List (PMF (Equiv.Perm α))) :
    orderedKernel (T := T) (ρ :: ρs) = kernel ρ * orderedKernel ρs := by
  simp only [orderedKernel]

/-- The entries of the ordered matrix product are the real masses of the pushforward of the
independent samples under composition and evaluation on the starting injection. -/
theorem composedLaw_toReal_eq_orderedKernel (ρs : List (PMF (Equiv.Perm α))) (e f : T ↪ α) :
    (composedLaw ρs e f).toReal = orderedKernel ρs e f := by
  induction ρs generalizing e with
  | nil =>
    simp [PMF.pure_apply, Matrix.one_apply, eq_comm]
    split <;> simp
  | cons ρ ρs ih =>
    rw [composedLaw_cons, mass_bind_apply, orderedKernel_cons, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [kernel_apply, ih]

/-- Repeating a single law gives the usual power of its transition matrix. -/
theorem orderedKernel_replicate (ρ : PMF (Equiv.Perm α)) (t : ℕ) :
    orderedKernel (T := T) (List.replicate t ρ) = kernel ρ ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, orderedKernel_cons, ih, pow_succ']

/-- For `t` independent samples of the same law, the mass of the final injection is the
corresponding entry of the `t`-th power of the one-step kernel. -/
theorem composedLaw_replicate_toReal_eq_pow (ρ : PMF (Equiv.Perm α)) (t : ℕ) (e f : T ↪ α) :
    (composedLaw (List.replicate t ρ) e f).toReal = (kernel ρ ^ t) e f := by
  rw [composedLaw_toReal_eq_orderedKernel, orderedKernel_replicate]

/-- The uniform distribution is stationary for the entire ordered product. -/
theorem uniformRow_vecMul_orderedKernel [Nonempty (T ↪ α)] [Finite (Equiv.Perm α)]
    (ρs : List (PMF (Equiv.Perm α))) :
    uniformRow ᵥ* orderedKernel ρs = (uniformRow : (T ↪ α) → ℝ) := by
  induction ρs with
  | nil => simp
  | cons ρ ρs ih =>
    rw [orderedKernel_cons, ← Matrix.vecMul_vecMul, uniformRow_vecMul_kernel, ih]

/-- If `u` is stationary for `Q`, the centered row of `P * Q` is obtained by multiplying
the deviations from `u`: the constant part of `Q` cancels against the zero-sum row of `P - u`. -/
private theorem sum_abs_mul_sub_le {S : Type*} [Fintype S] {P Q : Matrix S S ℝ}
    {u : S → ℝ} (hP : ∀ x, ∑ y, P x y = 1) (hu : ∑ y, u y = 1)
    (hQ : u ᵥ* Q = u) {b : ℝ} (hb : ∀ z, ∑ y, |Q z y - u y| ≤ b) (x : S) :
    ∑ y, |(P * Q) x y - u y| ≤ (∑ z, |P x z - u z|) * b := by
  have center (y : S) : (P * Q) x y - u y = ∑ z, (P x z - u z) * (Q z y - u y) := by
    have hQy : (∑ z, u z * Q z y) = u y := congrFun hQ y
    have hz : ∑ z, (P x z - u z) * u y = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP x, hu, sub_self, zero_mul]
    calc
      (P * Q) x y - u y = (∑ z, P x z * Q z y) - ∑ z, u z * Q z y := by
        rw [Matrix.mul_apply, hQy]
      _ = ∑ z, (P x z - u z) * Q z y := by simp only [sub_mul, Finset.sum_sub_distrib]
      _ = ∑ z, (P x z - u z) * (Q z y - u y) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  calc
    ∑ y, |(P * Q) x y - u y| = ∑ y, |∑ z, (P x z - u z) * (Q z y - u y)| :=
      Finset.sum_congr rfl fun y _ => congrArg abs (center y)
    _ ≤ ∑ y, ∑ z, |P x z - u z| * |Q z y - u y| := by
      apply Finset.sum_le_sum
      intro y _
      simp only [← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |P x z - u z| * ∑ y, |Q z y - u y| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ (∑ z, |P x z - u z|) * b := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)

/-- **Stochasticity of the ordered kernel.** Any suffix of the product, including the empty
suffix, is a stochastic transition matrix. -/
theorem orderedKernel_mem_rowStochastic (ρs : List (PMF (Equiv.Perm α))) :
    (orderedKernel ρs : Matrix (T ↪ α) (T ↪ α) ℝ) ∈ rowStochastic ℝ (T ↪ α) := by
  induction ρs with
  | nil =>
    rw [orderedKernel_nil]
    exact (rowStochastic ℝ (T ↪ α)).one_mem
  | cons ρ ρs ih =>
    rw [orderedKernel_cons]
    exact mul_mem (kernel_mem_rowStochastic ρ) ih

variable [Nonempty (T ↪ α)] [Finite (Equiv.Perm α)]

/-- **Data processing after the first permutation.** Applying the remaining independent
permutations cannot increase the first step's total variation distance from uniform. -/
theorem tvDist_orderedKernel_cons_le (ρ : PMF (Equiv.Perm α))
    (ρs : List (PMF (Equiv.Perm α))) (e : T ↪ α) :
    tvDist (orderedKernel (ρ :: ρs) e) uniformRow ≤ tvDist (kernel ρ e) uniformRow := by
  rw [orderedKernel_cons]
  change tvDist (kernel ρ e ᵥ* orderedKernel ρs) uniformRow ≤ tvDist (kernel ρ e) uniformRow
  calc
    _ = tvDist (kernel ρ e ᵥ* orderedKernel ρs) (uniformRow ᵥ* orderedKernel ρs) := by
      rw [uniformRow_vecMul_orderedKernel]
    _ ≤ _ := PoincareMixing.tvDist_vecMul_le (orderedKernel_mem_rowStochastic ρs) _ _

/-- **Mixing of the ordered transition matrix.** If each listed permutation law sends every
injection to within `δ` of uniform in one step, then any row of the nonempty ordered product has
total variation distance at most `(2 * δ)^ρs.length / 2` from uniform. The laws can differ. -/
theorem tvDist_orderedKernel_le (ρs : List (PMF (Equiv.Perm α))) (hne : ρs ≠ []) (δ : ℝ)
    (h : ∀ ρ ∈ ρs, ∀ e : T ↪ α, tvDist (kernel ρ e) uniformRow ≤ δ) (e : T ↪ α) :
    tvDist (orderedKernel ρs e) uniformRow ≤ (2 * δ) ^ ρs.length / 2 := by
  have h₂ : (0 : ℝ) < 2 := zero_lt_two
  by_cases hδ : 1 ≤ 2 * δ
  · cases ρs with
    | nil => exact (hne rfl).elim
    | cons ρ ρs =>
      calc
        _ ≤ tvDist (kernel ρ e) uniformRow := tvDist_orderedKernel_cons_le ρ ρs e
        _ ≤ δ := h ρ (by simp) e
        _ ≤ _ := by
          apply (le_div_iff₀ h₂).2
          rw [mul_comm δ, List.length_cons, pow_succ']
          exact le_mul_of_one_le_right (zero_le_one.trans hδ) (one_le_pow₀ hδ)
  have oneStep {ρ : PMF (Equiv.Perm α)} (hh : ∀ x : T ↪ α, tvDist (kernel ρ x) uniformRow ≤ δ)
      (x : T ↪ α) : ∑ y, |kernel ρ x y - uniformRow y| ≤ 2 * δ := by
    simpa only [tvDist_eq_sum_abs_sub_div_two, div_le_iff₀ h₂, mul_comm δ] using hh x
  simp only [tvDist_eq_sum_abs_sub_div_two, div_le_div_iff_of_pos_right h₂]
  induction ρs generalizing e with
  | nil => exact (hne rfl).elim
  | cons ρ ρs ih =>
    cases ρs with
    | nil =>
      simpa using oneStep (h ρ (by simp)) e
    | cons τ τs =>
      have hrow := sum_row_of_mem_rowStochastic (kernel_mem_rowStochastic (T := T) ρ)
      have htail : ∀ z : T ↪ α,
          ∑ y, |orderedKernel (τ :: τs) z y - uniformRow y| ≤ (2 * δ) ^ (τ :: τs).length :=
        fun z => ih (by simp) (fun p hp => h p (List.mem_cons_of_mem _ hp)) z
      have hb : 0 ≤ (2 * δ) ^ (τ :: τs).length :=
        (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (htail e)
      rw [orderedKernel_cons, List.length_cons, pow_succ']
      exact (sum_abs_mul_sub_le hrow sum_uniformRow (uniformRow_vecMul_orderedKernel (τ :: τs))
        htail e).trans (mul_le_mul_of_nonneg_right (oneStep (h ρ (by simp)) e) hb)

end Matrix

variable [Nonempty (T ↪ α)] [Finite (Equiv.Perm α)]

/-- Suppose each law in a nonempty list sends every starting injection to within half-ℓ₁
distance `δ` of uniform in one step. Composing independent draws from the laws in list order
then sends any starting injection to within `(2 * δ) ^ ρs.length / 2` of uniform. -/
theorem tvDist_composedLaw_le (ρs : List (PMF (Equiv.Perm α))) (hne : ρs ≠ []) (δ : ℝ)
    (h : ∀ ρ ∈ ρs, ∀ e : T ↪ α, tvDist (kernel ρ e) uniformRow ≤ δ) (e : T ↪ α) :
    tvDist (fun f => (composedLaw ρs e f).toReal) uniformRow ≤ (2 * δ) ^ ρs.length / 2 := by
  classical
  simpa only [composedLaw_toReal_eq_orderedKernel] using tvDist_orderedKernel_le ρs hne δ h e

/-- **Contraction of composed random permutations.** If the law of a single permutation from
`ρ` sends every injection to within `δ` of uniform, then the composition of `t ≥ 1` independent
samples from `ρ` sends every injection to within `(2 * δ)^t / 2` of uniform. -/
theorem tvDist_composedLaw_replicate_le (ρ : PMF (Equiv.Perm α)) (δ : ℝ)
    (h : ∀ e : T ↪ α, tvDist (kernel ρ e) uniformRow ≤ δ) {t : ℕ} (ht : 1 ≤ t)
    (e : T ↪ α) :
    tvDist (fun f => (composedLaw (List.replicate t ρ) e f).toReal) uniformRow ≤
      (2 * δ) ^ t / 2 := by
  have hne : List.replicate t ρ ≠ [] := by
    intro he
    have hzero : t = 0 := by simpa using congrArg List.length he
    exact (Nat.ne_of_gt ht) hzero
  have h' : ∀ p ∈ List.replicate t ρ, ∀ x : T ↪ α, tvDist (kernel p x) uniformRow ≤ δ := by
    intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact h
  simpa only [List.length_replicate] using tvDist_composedLaw_le _ hne δ h' e

section Measure

variable [MeasurableSpace (T ↪ α)] [MeasurableSingletonClass (T ↪ α)]

/-- **Mixing for independent, differently distributed permutations.** On the finite injection
space with measurable singletons, suppose every listed law sends each starting injection to
within statistical distance `δ` of uniform in one step. Postcomposing by the independent
samples in chronological order gives distance at most `(2 * δ)^ρs.length / 2` for a nonempty list.
The distance is the supremum of the absolute probability difference on measurable events. -/
theorem totalVariationDist_composedLaw_le (ρs : List (PMF (Equiv.Perm α))) (hne : ρs ≠ [])
    (δ : ℝ) (h : ∀ ρ ∈ ρs, ∀ e : T ↪ α,
      totalVariationDist (stepLaw ρ e).toMeasure (PMF.uniformFintype (T ↪ α)).toMeasure ≤ δ)
    (e : T ↪ α) :
    totalVariationDist (composedLaw ρs e).toMeasure (PMF.uniformFintype (T ↪ α)).toMeasure ≤
      (2 * δ) ^ ρs.length / 2 := by
  rw [totalVariationDist_toMeasure_eq_tvDist]
  apply tvDist_composedLaw_le ρs hne δ _ e
  intro ρ hρ x
  have hx := h ρ hρ x
  rw [totalVariationDist_toMeasure_eq_tvDist] at hx
  exact hx

/-- **Contraction of composed random permutations.** On the finite space of injections
`T ↪ α` with measurable singletons, suppose that postcomposing any starting injection by a
permutation drawn from `ρ` gives a law of statistical distance at most `δ` from uniform. For
`t ≥ 1` independent draws from `ρ`, postcompose by their composition, with the first-drawn
permutation acting first. The resulting law has statistical distance at most `(2 * δ)^t / 2`
from uniform, where statistical distance is the measurable-event supremum. -/
theorem totalVariationDist_composedLaw_replicate_le (ρ : PMF (Equiv.Perm α)) (δ : ℝ)
    (h : ∀ e : T ↪ α,
      totalVariationDist (stepLaw ρ e).toMeasure (PMF.uniformFintype (T ↪ α)).toMeasure ≤ δ)
    {t : ℕ} (ht : 1 ≤ t) (e : T ↪ α) :
    totalVariationDist (composedLaw (List.replicate t ρ) e).toMeasure
      (PMF.uniformFintype (T ↪ α)).toMeasure ≤ (2 * δ) ^ t / 2 := by
  rw [totalVariationDist_toMeasure_eq_tvDist]
  apply tvDist_composedLaw_replicate_le ρ δ _ ht e
  intro x
  have hx := h x
  rw [totalVariationDist_toMeasure_eq_tvDist] at hx
  exact hx

end Measure

end MathlibExt.Probability.PermutationTupleKernel
