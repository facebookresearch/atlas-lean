/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Inv
public import MathlibExt.Probability.DirichletForm.SpectralGap

/-!
# Absolute spectral gap of a finite reversible chain

The Rayleigh quotients use the prescribed weighted pairing. For strictly positive stationary
weights, the norm ratios use that pairing's norm rather than the unweighted Euclidean norm.
The absolute Rayleigh supremum can distinguish the absolute gap from the ordinary gap when
there are negative eigenvalues.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*}

/-- The lazy version `(1 / 2) • (1 + P)` of a square matrix `P`. -/
noncomputable def lazyTransition [DecidableEq S]
    (P : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix S S ℝ) + P)

/-- The lazy transition matrix is the average of the identity and the original transition. -/
theorem lazyTransition_eq [DecidableEq S] (P : Matrix S S ℝ) :
    lazyTransition P = (1 / 2 : ℝ) • ((1 : Matrix S S ℝ) + P) := by
  rfl
variable [Fintype S]

/-- The real pairing of two functions on a finite state space, with weights `π`. -/
noncomputable def weightedPairing (π f g : S → ℝ) : ℝ := ∑ x, π x * f x * g x

/-- The weighted pairing is the sum of the pointwise weighted products. -/
theorem weightedPairing_eq_sum (π f g : S → ℝ) :
    weightedPairing π f g = ∑ x, π x * f x * g x := by
  rw [weightedPairing]

/-- The nonzero functions with zero mean under the weights `π`. -/
abbrev MeanZeroVector (π : S → ℝ) := {f : S → ℝ // f ≠ 0 ∧ ∑ x, π x * f x = 0}

/-- The modulus of the pairing of `f` with `P *ᵥ f`, divided by the self-pairing of `f`. -/
noncomputable def absRayleigh (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  |weightedPairing π f (P *ᵥ f)| / weightedPairing π f f

/-- The absolute Rayleigh quotient uses the modulus of the numerator and the unchanged
self-pairing in the denominator. -/
theorem absRayleigh_eq (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    absRayleigh π P f = |weightedPairing π f (P *ᵥ f)| / weightedPairing π f f := by
  rw [absRayleigh]

/-- The supremum of the absolute Rayleigh quotients on nonzero mean-zero functions. -/
noncomputable def contractionFactor (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π => absRayleigh π P f.val)

/-- The contraction factor is the supremum of the absolute Rayleigh quotients over nonzero
mean-zero functions. -/
theorem contractionFactor_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    contractionFactor π P = sSup (Set.range fun f : MeanZeroVector π => absRayleigh π P f.val) := by
  rw [contractionFactor]

/-- On nonzero mean-zero functions, take the supremum of the square root of the ratio of
self-pairings after and before applying `P`. For positive weights these are weighted norm ratios. -/
noncomputable def l2ContractionFactor (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π =>
    √(weightedPairing π (P *ᵥ f.val) (P *ᵥ f.val) / weightedPairing π f.val f.val))

/-- The exact self-pairing formula for the supremum over nonzero mean-zero functions. -/
theorem l2ContractionFactor_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    l2ContractionFactor π P = sSup (Set.range fun f : MeanZeroVector π =>
      √(weightedPairing π (P *ᵥ f.val) (P *ᵥ f.val) / weightedPairing π f.val f.val)) := by
  rw [l2ContractionFactor]

/-- The supremum of signed Rayleigh quotients on nonzero mean-zero functions. -/
noncomputable def signedRayleighSup (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π =>
    weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val)

/-- The signed Rayleigh supremum retains the sign of the numerator. -/
theorem signedRayleighSup_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    signedRayleighSup π P = sSup (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) := by
  rw [signedRayleighSup]

/-- The absolute spectral gap is one minus the absolute contraction factor. -/
noncomputable def absoluteGap (π : S → ℝ) (P : Matrix S S ℝ) : ℝ := 1 - contractionFactor π P
/-- The absolute gap is computed from the absolute Rayleigh supremum, not the signed one. -/
theorem absoluteGap_eq_one_sub (π : S → ℝ) (P : Matrix S S ℝ) :
    absoluteGap π P = 1 - contractionFactor π P := by
  rw [absoluteGap]

/-- The relaxation time is the extended nonnegative reciprocal of the absolute spectral gap. -/
noncomputable def relaxationTime (π : S → ℝ) (P : Matrix S S ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (absoluteGap π P))⁻¹

/-- The extended-real reciprocal gives the relaxation time and allows an infinite value. -/
theorem relaxationTime_eq_inv (π : S → ℝ) (P : Matrix S S ℝ) :
    relaxationTime π P = (ENNReal.ofReal (absoluteGap π P))⁻¹ := by
  rw [relaxationTime]

/-- A chain with zero absolute gap has infinite relaxation time. -/
theorem relaxationTime_eq_top_of_gap_eq_zero {π : S → ℝ} {P : Matrix S S ℝ}
    (h : absoluteGap π P = 0) : relaxationTime π P = ⊤ := by
  simp [relaxationTime_eq_inv, h]

/-- A reversible stochastic matrix does not increase the squared norm under nonnegative
stationary weights. This inequality holds without the mean-zero assumption. -/
theorem weightedPairing_mulVec_self_le [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (f : S → ℝ) : weightedPairing π (P *ᵥ f) (P *ᵥ f) ≤ weightedPairing π f f := by
  simpa only [weightedPairing, pow_two, mul_assoc] using
    PoincareMixing.sum_mul_sq_mulVec_le hπ hP hrev f

/-- The Dirichlet form of a reversible stochastic matrix is the weighted
inner product of f with (I - P)f. -/
theorem dirichletForm_eq_weightedPairing_sub
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) (f : S → ℝ) :
    DirichletForm.form π (P - 1) f f =
      weightedPairing π f f - weightedPairing π f (P *ᵥ f) := by
  have hrow : ∀ x, ∑ y, P x y = 1 := by
    intro x
    have hx := congrFun hP.2 x
    simpa [Matrix.mulVec, dotProduct] using hx
  rw [DirichletForm.form_sub_one_self_eq_sum_mul_sub_mulVec hrow hrev f]
  simp only [weightedPairing]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

/-- The weighted pairing of f with lazyTransition P *ᵥ f is half
the sum of the self-pairing of f and the pairing of f with P *ᵥ f. -/
theorem weightedPairing_lazyTransition_mulVec
    [DecidableEq S]
    (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    weightedPairing π f (lazyTransition P *ᵥ f) =
      (1 / 2 : ℝ) *
        (weightedPairing π f f + weightedPairing π f (P *ᵥ f)) := by
  simp only [lazyTransition, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec,
    weightedPairing, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ x, π x * f x * ((1 / 2 : ℝ) * (f + P *ᵥ f) x))
        = ∑ x, (1 / 2 : ℝ) *
            (π x * f x * f x + π x * f x * (P *ᵥ f) x) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Pi.add_apply]
          ring
    _ = (1 / 2 : ℝ) *
          (∑ x, π x * f x * f x +
            ∑ x, π x * f x * (P *ᵥ f) x) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- The absolute spectral gap of lazyTransition P is one minus the
supremum of its absolute Rayleigh quotients over nonzero mean-zero functions. -/
theorem lazy_absoluteGap_eq
    [DecidableEq S]
    (π : S → ℝ) (P : Matrix S S ℝ) :
    absoluteGap π (lazyTransition P) =
      1 - sSup (Set.range fun f : MeanZeroVector π =>
        |weightedPairing π f.val (lazyTransition P *ᵥ f.val)| /
          weightedPairing π f.val f.val) := by
  simp [absoluteGap, contractionFactor, absRayleigh]

/-- For nonnegative weights π and a stochastic matrix P in detailed
balance with π, the π-weighted quadratic form of lazyTransition P
is nonnegative for every f. -/
theorem weightedPairing_lazyTransition_mulVec_nonneg
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P)
    (f : S → ℝ) :
    0 ≤ weightedPairing π f (lazyTransition P *ᵥ f) := by
  rw [weightedPairing_lazyTransition_mulVec]
  let g := P *ᵥ f
  have hquad :
      0 ≤ weightedPairing π (f + g) (f + g) := by
    unfold weightedPairing
    apply Finset.sum_nonneg
    intro x hx
    convert mul_nonneg (hπ x) (sq_nonneg ((f + g) x)) using 1; ring
  have hcross :
      (∑ x, π x * g x * f x) =
        (∑ x, π x * f x * g x) := by
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hexpand :
      weightedPairing π (f + g) (f + g) =
        weightedPairing π f f +
          2 * weightedPairing π f g +
          weightedPairing π g g := by
    unfold weightedPairing
    simp only [Pi.add_apply]
    calc
      (∑ x, π x * (f x + g x) * (f x + g x))
          = ∑ x, (π x * f x * f x +
              π x * f x * g x +
              π x * g x * f x +
              π x * g x * g x) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (∑ x, π x * f x * f x) +
            (∑ x, π x * f x * g x) +
            (∑ x, π x * g x * f x) +
            (∑ x, π x * g x * g x) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ x, π x * f x * f x) +
            2 * (∑ x, π x * f x * g x) +
            (∑ x, π x * g x * g x) := by
            rw [hcross]
            ring
  have hbound := weightedPairing_mulVec_self_le hπ hP hrev f
  have hnonneg : 0 ≤ weightedPairing π f f := by
    unfold weightedPairing
    apply Finset.sum_nonneg
    intro x hx
    convert mul_nonneg (hπ x) (sq_nonneg (f x)) using 1; ring
  rw [hexpand] at hquad
  dsimp [g] at hbound hquad
  linarith

/-- For nonnegative weights π and a stochastic matrix P in detailed
balance with π, the absolute Rayleigh quotient of lazyTransition P
at f equals its signed Rayleigh quotient. -/
theorem lazy_absRayleigh_eq_signed
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P)
    (f : S → ℝ) :
    absRayleigh π (lazyTransition P) f =
      weightedPairing π f (lazyTransition P *ᵥ f) /
        weightedPairing π f f := by
  unfold absRayleigh
  have hnonneg :=
    weightedPairing_lazyTransition_mulVec_nonneg hπ hP hrev f
  rw [abs_of_nonneg hnonneg]

/-- For nonnegative weights π and a stochastic matrix P in detailed
balance with π, the absolute spectral gap of lazyTransition P is nonnegative. -/
theorem lazy_absoluteGap_nonneg
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) :
    0 ≤ absoluteGap π (lazyTransition P) := by
  unfold absoluteGap contractionFactor
  apply sub_nonneg.mpr
  let R := Set.range
    (fun f : MeanZeroVector π =>
      absRayleigh π (lazyTransition P) f.val)
  have hbound : ∀ f : MeanZeroVector π,
      absRayleigh π (lazyTransition P) f.val ≤ 1 := by
    intro f
    let g := f.val
    let A := weightedPairing π g g
    let N := weightedPairing π g (lazyTransition P *ᵥ g)
    have hA : 0 ≤ A := by
      dsimp [A, weightedPairing]
      apply Finset.sum_nonneg
      intro x hx
      simpa [pow_two, mul_assoc] using
        mul_nonneg (hπ x) (sq_nonneg (g x))
    have hrow : ∀ x, ∑ y, P x y = 1 := by
      intro x
      have hx := congrFun hP.2 x
      simpa [Matrix.mulVec, dotProduct] using hx
    have hform :=
      DirichletForm.form_sub_one_self_nonneg
        hπ hP.1 hrow g
    rw [dirichletForm_eq_weightedPairing_sub hP hrev g] at hform
    have hB :
        weightedPairing π g (P *ᵥ g) ≤ A := by
      dsimp [A]
      linarith
    have hNnonneg : 0 ≤ N := by
      dsimp [N]
      exact weightedPairing_lazyTransition_mulVec_nonneg hπ hP hrev g
    have hNleA : N ≤ A := by
      dsimp [N]
      rw [weightedPairing_lazyTransition_mulVec]
      dsimp [A]
      linarith
    by_cases hAzero : A = 0
    · have hNzero : N = 0 := by
        apply le_antisymm
        · simpa [hAzero] using hNleA
        · exact hNnonneg
      change |N| / A ≤ 1
      rw [hNzero, hAzero]
      norm_num
    · have hApos : 0 < A :=
        lt_of_le_of_ne hA (Ne.symm hAzero)
      rw [lazy_absRayleigh_eq_signed hπ hP hrev g]
      change N / A ≤ 1
      exact (div_le_one hApos).2 hNleA
  by_cases hne : R.Nonempty
  · apply csSup_le hne
    rintro r ⟨f, rfl⟩
    exact hbound f
  · have hR : R = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    simp [R, hR]

end MathlibExt.Probability.AbsoluteSpectralGap