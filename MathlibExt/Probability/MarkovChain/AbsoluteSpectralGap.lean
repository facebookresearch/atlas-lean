/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Inv
public import MathlibExt.Probability.DirichletForm.SpectralGap

import Mathlib.Analysis.InnerProductSpace.Spectrum
import MathlibExt.Probability.DirichletForm.LogSobolevGap

/-!
# Absolute spectral gap of a finite reversible chain

This file defines the absolute spectral gap, contraction factors, and relaxation time
for finite-state chains. It also defines the lazy transition `lazyTransition` and proves
that the absolute spectral gap is nonnegative for reversible stochastic matrices with
nonnegative weights.

For a finite row-stochastic matrix on at least two states and a strictly positive probability
law whose weights sum to one and satisfy detailed balance with the matrix,
`contractionFactor_spec` shows that the absolute Rayleigh supremum and the weighted $L^2$ norm
contraction factor both equal the largest modulus of a mean-zero eigenvalue, and that the absolute
spectral gap lies in `[0, 1]`. For such a chain, `spectralGap_eq_and_lazy` shows that the ordinary
Dirichlet gap is one minus the signed Rayleigh supremum on nonzero mean-zero functions, and that on
the lazy matrix `(I + P)/2` the absolute and ordinary gaps agree and equal half the original
ordinary gap.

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

/-- The self-pairing is nonnegative when the weights `π` are nonnegative. -/
theorem weightedPairing_self_nonneg
    {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) :
    0 ≤ weightedPairing π f f := by
  unfold weightedPairing
  apply Finset.sum_nonneg
  intro x hx
  simpa [pow_two, mul_assoc] using
    (mul_nonneg (hπ x) (sq_nonneg (f x)))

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

/-- The Dirichlet form of a reversible stochastic matrix is the
weighted pairing of `f` with `(I - P)f`. -/
theorem dirichletForm_eq_weightedPairing_sub
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) (f : S → ℝ) :
    DirichletForm.form π (P - 1) f f =
      weightedPairing π f f - weightedPairing π f (P *ᵥ f) := by
  have hrow : ∀ x, ∑ y, P x y = 1 :=
    sum_row_of_mem_rowStochastic hP
  rw [DirichletForm.form_sub_one_self_eq_sum_mul_sub_mulVec hrow hrev f]
  simp only [weightedPairing]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

/-- The weighted pairing of `f` with `lazyTransition P *ᵥ f` is the
average of its self-pairing and its pairing with `P *ᵥ f`. -/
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

/-- For nonnegative weights `π` and a stochastic matrix `P` in
detailed balance with `π`, the weighted pairing of `f` with
`lazyTransition P *ᵥ f` is nonnegative. -/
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
    0 ≤ weightedPairing π (f + g) (f + g) :=
  weightedPairing_self_nonneg hπ (f + g)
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
  rw [hexpand] at hquad
  dsimp [g] at hbound hquad
  linarith

/-- The absolute weighted pairing with `P *ᵥ f` is bounded by the
self-pairing for nonnegative weights and a reversible stochastic matrix. -/
theorem abs_weightedPairing_mulVec_le
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P)
    (f : S → ℝ) :
    |weightedPairing π f (P *ᵥ f)| ≤ weightedPairing π f f := by
  let A := weightedPairing π f f
  let B := weightedPairing π f (P *ᵥ f)
  have hrow : ∀ x, ∑ y, P x y = 1 :=
    sum_row_of_mem_rowStochastic hP
  have hform :=
    DirichletForm.form_sub_one_self_nonneg hπ hP.1 hrow f
  rw [dirichletForm_eq_weightedPairing_sub hP hrev f] at hform
  have hB : B ≤ A := by
    dsimp [A, B]
    linarith
  have hN :=
    weightedPairing_lazyTransition_mulVec_nonneg hπ hP hrev f
  rw [weightedPairing_lazyTransition_mulVec] at hN
  have hlower : -A ≤ B := by
    dsimp [A, B]
    linarith
  exact abs_le.mpr ⟨hlower, hB⟩

/-- For nonnegative weights `π` and a stochastic matrix `P` in
detailed balance with `π`, the absolute Rayleigh quotient of
`lazyTransition P` at `f` equals its signed Rayleigh quotient. -/
theorem absRayleigh_lazyTransition_eq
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

/-- The absolute spectral gap is nonnegative for nonnegative weights
and a reversible stochastic matrix. -/
theorem absoluteGap_nonneg
    [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) :
    0 ≤ absoluteGap π P := by
  rw [absoluteGap_eq_one_sub, contractionFactor_eq_sSup]
  apply sub_nonneg.mpr
  apply Real.sSup_le
  · intro x hx
    rcases hx with ⟨f, rfl⟩
    change absRayleigh π P (f : S → ℝ) ≤ 1
    rw [absRayleigh_eq]
    have hpair :=
      abs_weightedPairing_mulVec_le hπ hP hrev f.val
    have hA : 0 ≤ weightedPairing π f.val f.val :=
      weightedPairing_self_nonneg hπ f.val
    exact div_le_one_of_le₀ hpair hA
  · norm_num

/-- For strictly positive weights `π` on a finite set, send `f` to the Euclidean vector with
coordinate `√(π x) * f x` at each state `x`. -/
noncomputable def weightedCoordinates {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S :=
  (LinearEquiv.piCongrRight fun x =>
    LinearEquiv.smulOfNeZero ℝ ℝ (√(π x)) (Real.sqrt_pos.2 (hπ x)).ne').trans
      (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm

open scoped RealInnerProductSpace in
/-- For strictly positive weights `π`, the Euclidean inner product of the scaled coordinates
of `f` and `g` equals their weighted pairing `∑ x, π x * f x * g x`. -/
theorem inner_weightedCoordinates {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (f g : S → ℝ) :
    ⟪weightedCoordinates hπ f, weightedCoordinates hπ g⟫ = weightedPairing π f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, weightedPairing, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (√(π x) * g x) * star (√(π x) * f x) = π x * f x * g x
  rw [star_trivial]
  calc
    _ = (√(π x)) ^ 2 * f x * g x := by ring
    _ = _ := by rw [Real.sq_sqrt (hπ x).le]

private theorem exists_meanZeroVector [Nontrivial S] {π : S → ℝ} (hπ₁ : ∑ x, π x = 1) :
    Nonempty (MeanZeroVector π) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f (x : S) : ℝ := (if x = a then 1 else 0) - π a
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro hf
    have ha := congrFun hf a
    have hb := congrFun hf b
    simp [f] at ha
    simp [f, hab.symm] at hb
    linarith
  · simp_rw [f, mul_sub]
    simp [Finset.sum_sub_distrib, mul_ite, ← Finset.sum_mul, hπ₁]

-- The largest eigenvalue modulus bounds the norm, by expanding in the orthonormal eigenbasis.
private theorem exists_eigenvector_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    ∃ (r : ℝ) (v : E), v ≠ 0 ∧ T v = r • v ∧ ∀ x, ‖T x‖ ≤ |r| * ‖x‖ := by
  let n := Module.finrank ℝ E
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = n)
  let r := hT.eigenvalues (rfl : Module.finrank ℝ E = n)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |r j|)
    Finset.univ_nonempty
  refine ⟨r i, b i, b.orthonormal.ne_zero i, hT.apply_eigenvectorBasis rfl i, fun x => ?_⟩
  have hcoord (j : Fin n) : b.repr (T x) j = r j * b.repr x j :=
    hT.eigenvectorBasis_apply_self_apply rfl x j
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).1
  rw [← b.repr.norm_map (T x), ← b.repr.norm_map x, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [hcoord, mul_pow, ← sq_abs (r j)]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 (hi j hj)) (sq_nonneg _)

open scoped RealInnerProductSpace in
/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the absolute Rayleigh supremum equals the weighted norm
contraction factor and is the greatest modulus of a mean-zero eigenvalue. The absolute gap lies
in `[0, 1]`. -/
theorem contractionFactor_spec [DecidableEq S] [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    contractionFactor π P = l2ContractionFactor π P ∧
      IsGreatest {a : ℝ | ∃ r : ℝ, a = |r| ∧
        ∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val} (contractionFactor π P) ∧
      absoluteGap π P ∈ Set.Icc 0 1 := by
  -- Scale each coordinate by √π, then restrict the conjugated map to the mean-zero subspace.
  let e := weightedCoordinates hπ
  let Q := e.conj P.mulVecLin
  have hQ (f : S → ℝ) : Q (e f) = e (P *ᵥ f) := by
    simp [Q]
  have hsym : Q.IsSymmetric := by
    intro u v
    obtain ⟨f, rfl⟩ := e.surjective u
    obtain ⟨g, rfl⟩ := e.surjective v
    rw [hQ, hQ, inner_weightedCoordinates, inner_weightedCoordinates]
    -- By detailed balance, each pairing is the negative of the corresponding Dirichlet form;
    -- symmetry of the form gives equality.
    have h := congrArg (fun x : ℝ => -x) (DirichletForm.form_comm π P g f)
    simpa [DirichletForm.form_eq_neg_sum_mul_mulVec hrev, weightedPairing, mul_comm, mul_left_comm,
      mul_assoc] using h
  let U := (ℝ ∙ e (1 : S → ℝ))ᗮ
  have hmean (f : S → ℝ) : e f ∈ U ↔ ∑ x, π x * f x = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_weightedCoordinates]
    simp [weightedPairing]
  have hU : ∀ x ∈ U, Q x ∈ U := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hsym, hQ, one_vecMul_of_mem_rowStochastic hP]
    exact hx
  let T := Q.restrict hU
  have hT : T.IsSymmetric := fun x y => hsym x.val y.val
  let z (f : MeanZeroVector π) : U := ⟨e f.val, (hmean f.val).2 f.property.2⟩
  have hz (f : MeanZeroVector π) : z f ≠ 0 := by
    intro he
    exact f.property.1 (e.map_eq_zero_iff.mp (congrArg Subtype.val he))
  obtain ⟨f₀⟩ := exists_meanZeroVector hπ₁
  let : Nontrivial U := ⟨⟨z f₀, 0, hz f₀⟩⟩
  obtain ⟨r, v, hv, heig, hbound⟩ := exists_eigenvector_norm_bound hT
  let f : MeanZeroVector π := ⟨e.symm v.val, by
    intro he
    apply hv
    apply Subtype.ext
    simpa using congrArg e he, (hmean _).1 (by simp [v.property])⟩
  have hzf : z f = v := Subtype.ext (e.apply_symm_apply v.val)
  have hmul (g : MeanZeroVector π) : (T (z g)).val = e (P *ᵥ g.val) := hQ g.val
  have hf : P *ᵥ f.val = r • f.val := by
    apply e.injective
    rw [← hmul, hzf, heig, map_smul, ← hzf]
    rfl
  have hself (g : MeanZeroVector π) : weightedPairing π g.val g.val = ‖z g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_weightedCoordinates hπ _ _).symm
  have himage (g : MeanZeroVector π) :
      weightedPairing π (P *ᵥ g.val) (P *ᵥ g.val) = ‖T (z g)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change _ = ⟪(T (z g)).val, (T (z g)).val⟫
    rw [hmul, inner_weightedCoordinates]
  let ratio (g : MeanZeroVector π) :=
    √(weightedPairing π (P *ᵥ g.val) (P *ᵥ g.val) / weightedPairing π g.val g.val)
  have hnorm (g : MeanZeroVector π) : ratio g = ‖T (z g)‖ / ‖z g‖ := by
    dsimp only [ratio]
    rw [hself, himage, ← div_pow, Real.sqrt_sq (by positivity)]
  have hratio (g : MeanZeroVector π) : ratio g ≤ |r| := by
    rw [hnorm, div_le_iff₀ (norm_pos_iff.mpr (hz g))]
    exact hbound (z g)
  have hray (g : MeanZeroVector π) : absRayleigh π P g.val ≤ ratio g := by
    have hpair : weightedPairing π g.val (P *ᵥ g.val) = ⟪z g, T (z g)⟫ := by
      change _ = ⟪e g.val, (T (z g)).val⟫
      rw [hmul, inner_weightedCoordinates]
    rw [absRayleigh_eq, hpair, hself, hnorm, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hz g)))]
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hz g)),
      mul_comm ‖T (z g)‖]
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (z g) (T (z g))
  have heigenRay (s : ℝ) (g : MeanZeroVector π) (hg : P *ᵥ g.val = s • g.val) :
      absRayleigh π P g.val = |s| := by
    have hs : 0 < weightedPairing π g.val g.val := by
      rw [hself]; exact sq_pos_of_pos (norm_pos_iff.mpr (hz g))
    have hp : weightedPairing π g.val (s • g.val) = s * weightedPairing π g.val g.val := by
      simp only [weightedPairing, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [absRayleigh_eq, hg, hp, abs_mul, abs_of_pos hs, mul_div_cancel_right₀ _ hs.ne']
  have hRayMax : IsGreatest (Set.range fun g : MeanZeroVector π => absRayleigh π P g.val) |r| :=
    ⟨⟨f, heigenRay r f hf⟩, fun _ ⟨g, hg⟩ => hg ▸ (hray g).trans (hratio g)⟩
  have hRatioMax : IsGreatest (Set.range ratio) |r| :=
    ⟨⟨f, le_antisymm (hratio f) (heigenRay r f hf ▸ hray f)⟩,
      fun _ ⟨g, hg⟩ => hg ▸ hratio g⟩
  have hfactor : contractionFactor π P = |r| := hRayMax.csSup_eq
  have hl2 : l2ContractionFactor π P = |r| := hRatioMax.csSup_eq
  refine ⟨hfactor.trans hl2.symm, ?_, absoluteGap_nonneg (fun x => (hπ x).le) hP hrev, ?_⟩
  · rw [hfactor]
    refine ⟨⟨r, rfl, f, hf⟩, ?_⟩
    rintro a ⟨s, rfl, g, hg⟩
    rw [← heigenRay s g hg]
    exact (hray g).trans (hratio g)
  · rw [absoluteGap_eq_one_sub, hfactor]
    exact sub_le_self _ (abs_nonneg _)

/-! ## The ordinary gap and the lazy chain -/

-- For strictly positive weights, the self-pairing of a nonzero function is positive.
private theorem weightedPairing_self_pos {π : S → ℝ} (hπ : ∀ x, 0 < π x) {g : S → ℝ}
    (hg : g ≠ 0) : 0 < weightedPairing π g g := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
  rw [weightedPairing_eq_sum]
  refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg (hπ y).le (mul_self_nonneg (g y))
  · rw [mul_assoc]
    exact mul_pos (hπ x) (mul_self_pos.mpr hx)

-- For weights summing to one, the variance of `f` is the self-pairing of `f` minus its mean.
private theorem weightedVariance_eq_weightedPairing_sub_mean {π : S → ℝ}
    (hπ₁ : ∑ x, π x = 1) (f : S → ℝ) :
    DirichletForm.weightedVariance π f =
      weightedPairing π (fun x => f x - ∑ y, π y * f y) (fun x => f x - ∑ y, π y * f y) := by
  rw [DirichletForm.weightedVariance_eq_sum_mul_sq_sub_mean π f hπ₁, weightedPairing_eq_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

section SpectralGapLazy

variable [DecidableEq S]

-- The signed Rayleigh quotients of a reversible stochastic matrix are at most one.
private theorem bddAbove_range_signedRayleigh {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    BddAbove (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact div_le_one_of_le₀ ((le_abs_self _).trans (abs_weightedPairing_mulVec_le hπ hP hrev f.val))
    (weightedPairing_self_nonneg hπ f.val)

-- The Dirichlet form of a kernel with unit row sums does not see constant shifts.
private theorem form_sub_one_sub_const {π : S → ℝ} {P : Matrix S S ℝ}
    (hrow : ∀ x, ∑ y, P x y = 1) (f : S → ℝ) (c : ℝ) :
    DirichletForm.form π (P - 1) (fun x => f x - c) (fun x => f x - c) =
      DirichletForm.form π (P - 1) f f := by
  simp only [DirichletForm.form_sub_one π hrow, sub_sub_sub_cancel_right]

-- The ordinary gap is one minus the signed Rayleigh supremum: centring a function at its mean
-- changes neither its Dirichlet form nor its variance.
private theorem spectralGap_eq_one_sub_signedRayleighSup [Nontrivial S] (π : S → ℝ)
    (P : Matrix S S ℝ) (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P = 1 - signedRayleighSup π P := by
  have hrow : ∀ x, ∑ y, P x y = 1 := sum_row_of_mem_rowStochastic hP
  have : Nonempty (MeanZeroVector π) := exists_meanZeroVector hπ₁
  let R : MeanZeroVector π → ℝ := fun f =>
    weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val
  have hbdd : BddAbove (Set.range R) :=
    bddAbove_range_signedRayleigh (fun x => (hπ x).le) hP hrev
  -- On a nonzero mean-zero `g`, the variance is the self-pairing.
  have hvar (g : S → ℝ) (hmean : ∑ x, π x * g x = 0) :
      DirichletForm.weightedVariance π g = weightedPairing π g g := by
    rw [weightedVariance_eq_weightedPairing_sub_mean hπ₁ g]
    simp [hmean]
  -- On a nonzero mean-zero `g`, the quotient of the Dirichlet form by the variance is `1 - R g`.
  have hquot (g : S → ℝ) (hg : g ≠ 0) (hmean : ∑ x, π x * g x = 0) :
      DirichletForm.form π (P - 1) g g / DirichletForm.weightedVariance π g =
        1 - weightedPairing π g (P *ᵥ g) / weightedPairing π g g := by
    rw [hvar g hmean, dirichletForm_eq_weightedPairing_sub hP hrev g, sub_div,
      div_self (weightedPairing_self_pos hπ hg).ne']
  have hset : (fun f => DirichletForm.form π (P - 1) f f / DirichletForm.weightedVariance π f) ''
      {f | DirichletForm.weightedVariance π f ≠ 0} = Set.range fun f => 1 - R f := by
    ext r
    constructor
    · rintro ⟨f, hf, rfl⟩
      -- Centre `f` at its mean.
      set c := ∑ y, π y * f y with hc
      have hf' : DirichletForm.weightedVariance π f =
          weightedPairing π (fun x => f x - c) (fun x => f x - c) :=
        weightedVariance_eq_weightedPairing_sub_mean hπ₁ f
      have hg : (fun x => f x - c) ≠ 0 := by
        intro h
        apply hf
        rw [hf', h]
        simp [weightedPairing]
      have hmean : ∑ x, π x * (f x - c) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ₁, one_mul, hc, sub_self]
      refine ⟨⟨fun x => f x - c, hg, hmean⟩, ?_⟩
      change 1 - weightedPairing π (fun x => f x - c) (P *ᵥ fun x => f x - c) /
          weightedPairing π (fun x => f x - c) (fun x => f x - c) = _
      rw [← hquot _ hg hmean, form_sub_one_sub_const hrow f c, hvar _ hmean, ← hf']
    · rintro ⟨g, rfl⟩
      refine ⟨g.val, ?_, hquot g.val g.property.1 g.property.2⟩
      change DirichletForm.weightedVariance π g.val ≠ 0
      rw [hvar g.val g.property.2]
      exact (weightedPairing_self_pos hπ g.property.1).ne'
  rw [DirichletForm.spectralGap, hset, signedRayleighSup]
  exact (Antitone.map_ciSup_of_continuousAt (f := fun r : ℝ => 1 - r)
    (continuous_sub_left (1 : ℝ)).continuousAt (fun a b hab => sub_le_sub_left hab 1)
    hbdd).symm

-- On the lazy chain, the absolute and the signed Rayleigh quotients agree.
private theorem contractionFactor_lazyTransition {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    contractionFactor π (lazyTransition P) = signedRayleighSup π (lazyTransition P) := by
  rw [contractionFactor_eq_sSup, signedRayleighSup_eq_sSup]
  simp only [absRayleigh_lazyTransition_eq hπ hP hrev]

-- Each signed Rayleigh quotient of the lazy chain is `1/2 + R/2`, with `R` that of the chain.
private theorem signedRayleighSup_lazyTransition [Nontrivial S] {π : S → ℝ}
    {P : Matrix S S ℝ} (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    signedRayleighSup π (lazyTransition P) = 1 / 2 + 1 / 2 * signedRayleighSup π P := by
  have : Nonempty (MeanZeroVector π) := exists_meanZeroVector hπ₁
  have hfun : (fun f : MeanZeroVector π =>
      weightedPairing π f.val (lazyTransition P *ᵥ f.val) / weightedPairing π f.val f.val) =
      fun f => 1 / 2 + 1 / 2 *
        (weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) := by
    funext f
    rw [weightedPairing_lazyTransition_mulVec, mul_div_assoc, add_div,
      div_self (weightedPairing_self_pos hπ f.property.1).ne']
    ring
  rw [signedRayleighSup_eq_sSup, signedRayleighSup_eq_sSup, hfun]
  exact (Monotone.map_ciSup_of_continuousAt (f := fun r : ℝ => 1 / 2 + 1 / 2 * r)
    (by fun_prop : Continuous fun r : ℝ => 1 / 2 + 1 / 2 * r).continuousAt
    (fun a b hab => by dsimp only; linarith)
    (bddAbove_range_signedRayleigh (fun x => (hπ x).le) hP hrev)).symm

/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the ordinary Dirichlet gap is one minus the signed Rayleigh
supremum on nonzero mean-zero functions. On the lazy matrix `(I + P)/2`, the absolute and
ordinary gaps agree and equal half the original ordinary gap. -/
theorem spectralGap_eq_and_lazy [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    let γ := DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P
    let lazyP : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)
    γ = 1 - signedRayleighSup π P ∧
      absoluteGap π lazyP = DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP ∧
      absoluteGap π lazyP = γ / 2 := by
  intro γ lazyP
  obtain ⟨hLP, hLrev⟩ := PoincareMixing.lazy_mem_rowStochastic_and_detailedBalance hP hrev
  have hgap : γ = 1 - signedRayleighSup π P :=
    spectralGap_eq_one_sub_signedRayleighSup π P hπ hπ₁ hP hrev
  have hlazy : DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP =
      1 - signedRayleighSup π lazyP :=
    spectralGap_eq_one_sub_signedRayleighSup π _ hπ hπ₁ hLP hLrev
  have habs : absoluteGap π lazyP = 1 - signedRayleighSup π lazyP :=
    (absoluteGap_eq_one_sub π _).trans
      (congrArg (1 - ·) (contractionFactor_lazyTransition (fun x => (hπ x).le) hP hrev))
  refine ⟨hgap, habs.trans hlazy.symm, ?_⟩
  have hsr : signedRayleighSup π lazyP = 1 / 2 + 1 / 2 * signedRayleighSup π P :=
    signedRayleighSup_lazyTransition hπ hπ₁ hP hrev
  rw [habs, hsr, hgap]
  ring

end SpectralGapLazy

end MathlibExt.Probability.AbsoluteSpectralGap
