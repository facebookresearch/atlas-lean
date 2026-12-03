/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sparse moments of nonnegative step densities

The finite exponent set `A` indexes coordinates, not a contiguous range of degrees.
Breakpoints are interior to the unit interval. A breakpoint belongs to the piece on its
left; the first piece includes zero. All moment sets use closure in `A → ℝ`.

Reference: Z. Rosen, G. Scholten and C. Vinzant, *Sparse moments of univariate step functions
and allele frequency spectra*, [arXiv:2012.14467v1](https://arxiv.org/abs/2012.14467v1), §§1–2.
-/

@[expose] public section

namespace SparseMoment

open MeasureTheory Set
open scoped Topology

/-- The sparse moment cone bundled with its closure under addition and nonnegative scaling.
Its faces are the nonempty cone faces of the closed set of moment vectors. -/
noncomputable def momentPointedCone (A : Finset ℕ) : PointedCone ℝ (A → ℝ) := by
  let C : PointedCone ℝ (A → ℝ) := {
    carrier := {v | ∃ μ : Measure ℝ, ∀ a : A,
      IntegrableOn (fun x : ℝ => x ^ (a : ℕ)) (Icc 0 1) μ ∧
      v a = ∫ x in Icc 0 1, x ^ (a : ℕ) ∂μ}
    zero_mem' := ⟨0, fun _ => by simp [IntegrableOn]⟩
    add_mem' := by
      rintro v w ⟨μ, hμ⟩ ⟨ν, hν⟩
      refine ⟨μ + ν, fun a => ⟨(hμ a).1.add_measure (hν a).1, ?_⟩⟩
      rw [Pi.add_apply, (hμ a).2, (hν a).2, Measure.restrict_add,
        integral_add_measure (hμ a).1 (hν a).1]
    smul_mem' := by
      rintro c v ⟨μ, hμ⟩
      let w : NNReal := ⟨c.val, c.property⟩
      refine ⟨w • μ, fun a => ⟨?_, ?_⟩⟩
      · rw [IntegrableOn, Measure.restrict_smul]
        exact (hμ a).1.integrable.smul_measure_nnreal
      · rw [Pi.smul_apply, (hμ a).2, Measure.restrict_smul, integral_smul_nnreal_measure]
        rfl }
  exact C.closure

/-- The closed cone of sparse moment vectors of nonnegative Borel measures on `[0,1]`.
Restricting the integrals to `[0,1]` discards any mass outside it. Requiring all selected
coordinates to be integrable rules out the default value of a divergent Bochner integral
without requiring a finite zeroth moment when zero is not selected. -/
noncomputable def momentCone (A : Finset ℕ) : Set (A → ℝ) := momentPointedCone A

@[simp] theorem coe_momentPointedCone (A : Finset ℕ) :
    (momentPointedCone A : Set (A → ℝ)) = momentCone A := rfl

/-- The `A`-moments of a density, integrated against Lebesgue measure on `[0,1]`. -/
noncomputable def densityMoment (A : Finset ℕ) (f : ℝ → ℝ) : A → ℝ :=
  fun a => ∫ x in (0 : ℝ)..1, x ^ (a : ℕ) * f x

/-- Nonnegative densities constant on the at most `k+1` cells cut out by `k` interior
breakpoints. Two points lie in the same cell exactly when all cuts lie on the same side of
both points, using the right-closed convention. Values outside `[0,1]` are immaterial. -/
def stepDensities (k : ℕ) : Set (ℝ → ℝ) :=
  {f | (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ ∃ cuts : Finset ℝ,
    (↑cuts : Set ℝ) ⊆ Ioo 0 1 ∧ cuts.card ≤ k ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ cuts, x ≤ t ↔ y ≤ t) → f x = f y}

/-- The closed set of sparse moments of nonnegative densities with at most `k` breaks.
This set need not be convex. -/
noncomputable def stepMoments (A : Finset ℕ) (k : ℕ) : Set (A → ℝ) :=
  closure (densityMoment A '' stepDensities k)

/-- Increasing and decreasing mean weakly monotone on `[0,1]`. -/
inductive Direction where
  | increasing
  | decreasing

/-- The nonnegative monotone densities in the chosen direction on `[0,1]`. -/
def monotoneDensities (d : Direction) : Set (ℝ → ℝ) :=
  {f | (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ match d with
    | .increasing => MonotoneOn f (Icc 0 1)
    | .decreasing => AntitoneOn f (Icc 0 1)}

/-- The closed cone of sparse moments of nonnegative monotone densities in one direction. -/
noncomputable def monotoneMoments (A : Finset ℕ) (d : Direction) : Set (A → ℝ) :=
  closure (densityMoment A '' monotoneDensities d)

/-- For a fixed direction `d`, the closure of the `A`-moment vectors of nonnegative step densities
that are monotone in direction `d` and have at most `k` breakpoints on `[0,1]`. -/
noncomputable def monotoneStepMoments (A : Finset ℕ) (k : ℕ) (d : Direction) : Set (A → ℝ) :=
  closure (densityMoment A '' (stepDensities k ∩ monotoneDensities d))

/-- The moment of a constant density at exponent `a` is its height divided by `a+1`. -/
theorem densityMoment_const (A : Finset ℕ) (c : ℝ) (a : A) :
    densityMoment A (fun _ => c) a = c / ((a : ℕ) + 1 : ℝ) := by
  simp [densityMoment, integral_pow, div_eq_mul_inv, mul_comm]

/-- With no breakpoints a step density is constant on the entire unit interval. -/
theorem mem_stepDensities_zero_iff (f : ℝ → ℝ) :
    f ∈ stepDensities 0 ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = c := by
  constructor
  · rintro ⟨hf, s, _, hs, h⟩
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact ⟨f 0, hf 0 hz, fun x hx => h x hx 0 hz (by simp [he])⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨fun x hx => (h x hx) ▸ hc, ∅, by simp, by simp,
      fun x hx y hy _ => (h x hx).trans (h y hy).symm⟩

/-- Every point of the sparse monomial curve is in the full moment cone, including at zero. -/
theorem monomial_mem_momentCone (A : Finset ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (fun a : A => t ^ (a : ℕ)) ∈ momentCone A := by
  refine subset_closure ⟨Measure.dirac t, fun a => ⟨?_, ?_⟩⟩
  · exact ((continuous_id.pow (a : ℕ)).continuousOn.integrableOn_compact isCompact_Icc)
  · simp [setIntegral_dirac, ht]

/-- Two distinct exponents already distinguish the point mass at one from every limit of
constant nonnegative densities. This gives the zero-breakpoint obstruction without assuming
that zero is one of the exponents. -/
theorem stepMoments_zero_ne_momentCone {A : Finset ℕ} (a b : A) (hab : a ≠ b) :
    stepMoments A 0 ≠ momentCone A := by
  let H : Set (A → ℝ) := {v | ((a : ℕ) + 1 : ℝ) * v a = ((b : ℕ) + 1 : ℝ) * v b}
  have hc : IsClosed H := isClosed_eq (continuous_const.mul (continuous_apply a))
    (continuous_const.mul (continuous_apply b))
  have hs : stepMoments A 0 ⊆ H := by
    apply closure_minimal _ hc
    rintro v ⟨f, hf, rfl⟩
    obtain ⟨c, _, he⟩ := (mem_stepDensities_zero_iff f).mp hf
    have h (i : A) : densityMoment A f i = c / ((i : ℕ) + 1 : ℝ) := by
      rw [← densityMoment_const A c i]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun x hx => congrArg (fun y => x ^ (i : ℕ) * y) (he x hx)
    change _ * densityMoment A f a = _ * densityMoment A f b
    rw [h a, h b]
    field_simp
  intro eq
  have hone := monomial_mem_momentCone A (t := 1) ⟨zero_le_one, le_rfl⟩
  rw [← eq] at hone
  have bad := hs hone
  change ((a : ℕ) + 1 : ℝ) * 1 ^ (a : ℕ) = ((b : ℕ) + 1 : ℝ) * 1 ^ (b : ℕ) at bad
  simp only [one_pow, mul_one, add_left_inj] at bad
  exact hab (Subtype.ext (by exact_mod_cast bad))

/-- With at most one prescribed exponent any nonnegative moment is obtained by a constant
step density, even with no breakpoints. This includes the empty set of exponents. -/
theorem stepMoments_eq_of_card_le_one (A : Finset ℕ) (k : ℕ) (hA : A.card ≤ 1) :
    stepMoments A k = momentCone A := by
  have hs : ∀ v ∈ stepMoments A k, ∀ a : A, 0 ≤ v a := by
    intro v hv a
    have hc : IsClosed {w : A → ℝ | 0 ≤ w a} := isClosed_le continuous_const (continuous_apply a)
    apply closure_minimal _ hc hv
    rintro _ ⟨f, hf, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one (fun x hx =>
      mul_nonneg (pow_nonneg hx.1 _) (hf.1 x hx))
  have hm : ∀ v ∈ momentCone A, ∀ a : A, 0 ≤ v a := by
    intro v hv a
    have hc : IsClosed {w : A → ℝ | 0 ≤ w a} := isClosed_le continuous_const (continuous_apply a)
    apply closure_minimal _ hc hv
    rintro w ⟨μ, hw⟩
    change 0 ≤ w a
    rw [(hw a).2]
    exact setIntegral_nonneg measurableSet_Icc (fun x hx => pow_nonneg hx.1 _)
  have hall (v : A → ℝ) (hv : ∀ a, 0 ≤ v a) : v ∈ stepMoments A k ∧ v ∈ momentCone A := by
    by_cases hne : A.Nonempty
    · obtain ⟨n, hn⟩ := hne
      let i : A := ⟨n, hn⟩
      have he (a : A) : a = i := (Finset.card_le_one_iff_subsingleton_coe.mp hA).allEq a i
      let c := v i * (n + 1 : ℝ)
      let w : NNReal := ⟨v i, hv i⟩
      constructor
      · apply subset_closure
        refine ⟨fun _ => c, ⟨fun _ _ => mul_nonneg (hv i) (by positivity), ∅, by simp, by simp,
          fun _ _ _ _ _ => rfl⟩, funext fun a => ?_⟩
        rw [he a, densityMoment_const]
        change v i * ((n : ℝ) + 1) / ((n : ℝ) + 1) = v i
        field_simp
      · apply subset_closure
        refine ⟨w • Measure.dirac 1, fun a => ⟨?_, ?_⟩⟩
        · exact (continuous_id.pow a.val).continuousOn.integrableOn_compact isCompact_Icc
        · rw [he a, Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_dirac]
          simp only [mem_Icc, zero_le_one, le_rfl, and_self, ite_true, one_pow]
          change v i = v i * 1
          exact (mul_one _).symm
    · have hfalse (a : A) : False := hne ⟨a.val, a.property⟩
      constructor
      · apply subset_closure
        exact ⟨fun _ => 0, ⟨fun _ _ => le_rfl, ∅, by simp, by simp, fun _ _ _ _ _ => rfl⟩,
          funext fun a => (hfalse a).elim⟩
      · exact subset_closure ⟨0, fun a => (hfalse a).elim⟩
  exact Set.Subset.antisymm (fun v hv => (hall v (hs v hv)).2)
    (fun v hv => (hall v (hm v hv)).1)

/-- The full sharp criterion at budget zero: constants fill the cone exactly when at most
one exponent is prescribed. -/
theorem stepMoments_zero_eq_iff (A : Finset ℕ) : stepMoments A 0 = momentCone A ↔ A.card ≤ 1 := by
  refine ⟨fun h => ?_, stepMoments_eq_of_card_le_one A 0⟩
  by_contra! hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact stepMoments_zero_ne_momentCone (⟨a, ha⟩ : A) ⟨b, hb⟩
    (fun e => hab (congrArg Subtype.val e)) h

end SparseMoment
