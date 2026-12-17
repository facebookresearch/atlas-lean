/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.GNSCyclicVector
public import MathlibExt.Probability.FiniteDist
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# States on star-ordered algebras, state-dependent norm and approximation

A state on a unital, star-ordered complex algebra with scalar-compatible involution is
represented by a positive linear functional `φ` with `φ 1 = 1`. Its state-dependent
seminorm measures errors of individual elements and squared errors of finite families,
weighted by a probability mass function on questions. The seminorm and error estimates
also apply to positive functionals without normalization. Only the realization by a
unit vector in a GNS Hilbert space needs a C*-algebra and normalization.

## References

* Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright and Henry Yuen, *MIP\* = RE*,
  [arXiv:2001.04383v4](https://arxiv.org/abs/2001.04383v4), §5.2, Definition 5.16
  and Fact 5.19, pp. 55–56. The finite-family definition here uses the exact bound
  `δ²`, rather than the source's `O(δ)` for families of POVMs on a vector state.
* Mikael de la Salle, *Orthogonalization of Positive Operator Valued Measures*,
  Comptes Rendus. Mathématique 360 (2022), 549–560, p. 551 (the seminorm before
  Theorem 4) and §2, p. 552 (states and vector states). Here the algebraic definition
  does not require a von Neumann algebra or normality of the state.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace NNReal

namespace PositiveLinearMap

variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [PartialOrder A] [StarOrderedRing A]

-- Mathlib's algebraic PreGNS API needs positive-minus-positive decomposition. In the
-- unital case it follows without any norm or functional calculus: use ((a ± 1) / 2)².
private theorem selfAdjointDecompose_of_complexAlgebra : SelfAdjointDecompose A := by
  constructor
  intro a ha
  let x := (1 / 2 : ℂ) • (a + 1)
  let y := (1 / 2 : ℂ) • (a - 1)
  refine ⟨star x * x, star y * y, star_mul_self_nonneg _, star_mul_self_nonneg _, ?_⟩
  simp only [x, y, star_smul, star_div₀, star_one, star_ofNat, star_add, star_sub, ha.star_eq,
    smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
  module

attribute [local instance] selfAdjointDecompose_of_complexAlgebra

/-- **State-dependent seminorm.** On a unital complex algebra `A` with a scalar-compatible
involution and a compatible partial order (`StarOrderedRing`), a positive complex-linear
functional `φ` determines the seminorm `a ↦ √(Re (φ (star a * a)))`. This is the norm of
`a` in the GNS pre-inner-product space, whose pairing is `(a, b) ↦ φ (star a * b)`.
A state is such a functional with `φ 1 = 1`; the formula also works without normalization.
It can vanish on nonzero elements, and no topology on `A` is assumed. See de la Salle,
*Orthogonalization of Positive Operator Valued Measures*, pp. 551–552. -/
def stateSeminorm (φ : A →ₚ[ℂ] ℂ) : Seminorm ℂ A :=
  (normSeminorm ℂ φ.PreGNS).comp φ.toPreGNS.toLinearMap

/-- **Value of the state-dependent seminorm.** For a positive complex-linear functional `φ`
on a unital, star-ordered complex algebra with scalar-compatible involution, the seminorm
at `a` is the square root of the real part of `φ (star a * a)`. -/
theorem stateSeminorm_apply (φ : A →ₚ[ℂ] ℂ) (a : A) :
    φ.stateSeminorm a = Real.sqrt (φ (star a * a)).re := by
  rw [stateSeminorm, Seminorm.comp_apply, coe_normSeminorm]
  simpa only [LinearEquiv.coe_coe, ofPreGNS_toPreGNS] using φ.preGNS_norm_def (φ.toPreGNS a)

/-- **Squared state-dependent seminorm.** For a positive complex-linear functional `φ`
on a unital, star-ordered complex algebra with scalar-compatible involution, the square of
its seminorm at `a` is the real part of `φ (star a * a)`. -/
theorem stateSeminorm_sq (φ : A →ₚ[ℂ] ℂ) (a : A) :
    φ.stateSeminorm a ^ 2 = (φ (star a * a)).re := by
  rw [stateSeminorm_apply, Real.sq_sqrt (φ.map_nonneg (star_mul_self_nonneg a)).1]

/-- **Cauchy–Schwarz for the state-dependent seminorm.** For a positive complex-linear
functional `φ` on a unital, star-ordered complex algebra with scalar-compatible involution,
`‖φ (star a * b)‖ ≤ φ.stateSeminorm a * φ.stateSeminorm b`. -/
theorem norm_map_star_mul_le_stateSeminorm (φ : A →ₚ[ℂ] ℂ) (a b : A) :
    ‖φ (star a * b)‖ ≤ φ.stateSeminorm a * φ.stateSeminorm b := by
  rw [stateSeminorm_apply, stateSeminorm_apply,
    ← Complex.norm_of_nonneg' (φ.map_nonneg (star_mul_self_nonneg a)),
    ← Complex.norm_of_nonneg' (φ.map_nonneg (star_mul_self_nonneg b))]
  exact norm_map_star_mul_le φ a b

/-- **Left contraction in the state-dependent seminorm.** For a positive complex-linear
functional `φ` on a unital, star-ordered complex algebra with scalar-compatible involution,
left multiplication by any `c` with `star c * c ≤ 1` does not increase the seminorm. -/
theorem stateSeminorm_mul_le_of_star_mul_self_le_one (φ : A →ₚ[ℂ] ℂ) (a : A) {c : A}
    (hc : star c * c ≤ 1) : φ.stateSeminorm (c * a) ≤ φ.stateSeminorm a := by
  have h := star_left_conjugate_le_conjugate hc a
  rw [stateSeminorm_apply, stateSeminorm_apply]
  exact Real.sqrt_le_sqrt (OrderHomClass.mono φ (by simpa [star_mul, mul_assoc] using h)).1

/-- **Closeness in a state.** For a positive complex-linear functional `φ` on a unital,
star-ordered complex algebra with scalar-compatible involution, `a` and `b` are `δ`-close
if their difference `a - b` has state-dependent seminorm at most `δ`. The real tolerance
`δ` can be zero (even for distinct elements); a negative tolerance never gives closeness.
There is no normalization requirement on `φ`. See de la Salle, *Orthogonalization of
Positive Operator Valued Measures*, p. 551, for the seminorm. -/
def StateClose (φ : A →ₚ[ℂ] ℂ) (δ : ℝ) (a b : A) : Prop := φ.stateSeminorm (a - b) ≤ δ

/-- **Squared criterion for closeness in a state.** For a positive complex-linear functional
`φ` on a unital, star-ordered complex algebra with scalar-compatible involution, `a` and `b`
are `δ`-close exactly when `δ` is nonnegative and the real part of `φ (star (a - b) * (a - b))`
is at most `δ²`. -/
theorem stateClose_iff_sq (φ : A →ₚ[ℂ] ℂ) (δ : ℝ) (a b : A) :
    φ.StateClose δ a b ↔ 0 ≤ δ ∧ (φ (star (a - b) * (a - b))).re ≤ δ ^ 2 := by
  rw [StateClose, ← stateSeminorm_sq]
  have h := apply_nonneg φ.stateSeminorm (a - b)
  exact ⟨fun hle ↦ ⟨h.trans hle, (sq_le_sq₀ h (h.trans hle)).mpr hle⟩,
    fun ⟨hδ, hle⟩ ↦ (sq_le_sq₀ h hδ).mp hle⟩

/-- **Errors add along a chain.** For a positive complex-linear functional on a unital,
star-ordered complex algebra with scalar-compatible involution, two successive comparisons
with real tolerances `δ` and `ε` give a comparison with tolerance `δ + ε`. -/
theorem StateClose.trans {φ : A →ₚ[ℂ] ℂ} {δ ε : ℝ} {a b c : A}
    (hab : φ.StateClose δ a b) (hbc : φ.StateClose ε b c) : φ.StateClose (δ + ε) a c := by
  unfold StateClose at *
  rw [← sub_add_sub_cancel a b c]
  exact (map_add_le_add φ.stateSeminorm _ _).trans (add_le_add hab hbc)

/-- **Closeness of finite families in a state.** Let `φ` be a positive complex-linear functional
on a unital, star-ordered complex algebra with scalar-compatible involution. Given a probability
mass function `μ` on a finite question type and two families indexed by questions and a common
finite outcome type, the families are `δ`-close for `δ ≥ 0` if the `μ`-weighted sum of the sums
of squared state-dependent seminorms of their differences is at most `δ²`. Outcomes are summed,
not averaged; the empty outcome sum is zero and questions of zero mass do not contribute.
No measurement or normalization hypotheses are imposed. This is the algebraic version of
Ji, Natarajan, Vidick, Wright and Yuen, *MIP\* = RE*, Definition 5.16 (arXiv:2001.04383v4),
with an exact squared tolerance instead of `O(δ)`. -/
def StateFamilyClose {Q O : Type*} [Fintype Q] [Fintype O]
    (φ : A →ₚ[ℂ] ℂ) (μ : PMF Q) (δ : ℝ≥0) (F G : Q → O → A) : Prop :=
  ∑ q, (μ q).toReal * ∑ o, φ.stateSeminorm (F q o - G q o) ^ 2 ≤ (δ : ℝ) ^ 2

/-- **Quadratic criterion for family closeness.** For a positive complex-linear functional `φ`
on a unital, star-ordered complex algebra with scalar-compatible involution, finite question
and outcome types, a probability mass function `μ` on questions and `δ ≥ 0`, the weighted
squared-error bound can be computed by summing `Re (φ (star D * D))` over outcomes for each
question, with `D` the corresponding difference of family entries. -/
theorem stateFamilyClose_iff {Q O : Type*} [Fintype Q] [Fintype O]
    (φ : A →ₚ[ℂ] ℂ) (μ : PMF Q) (δ : ℝ≥0) (F G : Q → O → A) :
    φ.StateFamilyClose μ δ F G ↔
      ∑ q, (μ q).toReal * ∑ o, (φ (star (F q o - G q o) * (F q o - G q o))).re ≤
        (δ : ℝ) ^ 2 := by
  simp only [StateFamilyClose, stateSeminorm_sq]

/-- **Pullback of a state and its seminorm.** Let `A` and `B` be unital, star-ordered complex
algebras with scalar-compatible involutions. Along a monotone unital complex star-algebra
homomorphism `f : A → B`, a normalized positive functional `φ` on `B` pulls back to a
normalized positive functional `ψ = φ ∘ f` on `A`. Its seminorm at `a` equals the seminorm
of `f a` in `φ`. -/
theorem exists_state_pullback [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [PartialOrder B] [StarOrderedRing B] (φ : B →ₚ[ℂ] ℂ) (hφ : φ 1 = 1)
    (f : A →⋆ₐ[ℂ] B) (hf : Monotone f) :
    ∃ ψ : A →ₚ[ℂ] ℂ, (∀ a, ψ a = φ (f a)) ∧ ψ 1 = 1 ∧
      ∀ a, ψ.stateSeminorm a = φ.stateSeminorm (f a) := by
  let fₚ : A →ₚ[ℂ] B := ⟨f.toAlgHom.toLinearMap, hf⟩
  refine ⟨φ.comp fₚ, fun _ ↦ rfl, ?_, fun a ↦ ?_⟩
  · change φ (f 1) = 1
    rwa [map_one]
  · rw [stateSeminorm_apply, stateSeminorm_apply]
    change Real.sqrt (φ (f (star a * a))).re = _
    rw [map_mul, map_star]

/-- **GNS realization of the state-dependent seminorm.** For a normalized positive
complex-linear functional `φ` on a unital C*-algebra `C` with compatible partial order,
there is a unit vector `ξ` in the GNS Hilbert space such that the state-dependent seminorm
of each `a` equals `‖πφ(a) ξ‖`, where `πφ` is the GNS representation. -/
theorem exists_stateSeminorm_eq_gns_norm {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] (φ : C →ₚ[ℂ] ℂ) (hφ : φ 1 = 1) :
    ∃ ξ : φ.GNS, ‖ξ‖ = 1 ∧ ∀ a, φ.stateSeminorm a = ‖φ.gnsStarAlgHom a ξ‖ := by
  obtain ⟨ξ, hξ, hCoeff, _⟩ := φ.exists_gns_cyclic_vector hφ
  refine ⟨ξ, hξ, fun a ↦ ?_⟩
  rw [stateSeminorm_apply, hCoeff, map_mul, map_star, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h : (inner ℂ (φ.gnsStarAlgHom a ξ) (φ.gnsStarAlgHom a ξ)).re =
      ‖φ.gnsStarAlgHom a ξ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h, Real.sqrt_sq (norm_nonneg _)]

end PositiveLinearMap

namespace Matrix

open MathlibExt.Probability.FiniteDist
open scoped MatrixOrder Kronecker

variable {n : Type*} [Fintype n]

/-- **Vector states on matrices.** For a finite index type with decidable equality and a
complex vector `v` with `star v ⬝ᵥ v = 1` (squared Euclidean norm one), the functional
`M ↦ star v ⬝ᵥ (M *ᵥ v)` is positive for the positive semidefinite order and takes the
value one at the identity. See de la Salle, *Orthogonalization of Positive Operator
Valued Measures*, §2, p. 552. -/
theorem exists_vector_state [DecidableEq n] (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ φ : Matrix n n ℂ →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ M, φ M = star v ⬝ᵥ (M *ᵥ v) := by
  let L := (dotProductBilin ℂ ℂ (star v)).comp ((mulVecBilin ℂ ℂ).flip v)
  let φ : Matrix n n ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ L fun M hM ↦
    (nonneg_iff_posSemidef.mp hM).dotProduct_mulVec_nonneg v
  refine ⟨φ, ?_, fun _ ↦ rfl⟩
  change star v ⬝ᵥ ((1 : Matrix n n ℂ) *ᵥ v) = 1
  rwa [one_mulVec]

/-- **Density-matrix states.** For a finite index type with decidable equality and a positive
semidefinite complex matrix `ρ` of trace one, the functional `M ↦ trace (ρ * M)` is positive
for the positive semidefinite order and takes the value one at the identity. -/
theorem exists_density_state [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∃ φ : Matrix n n ℂ →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ M, φ M = (ρ * M).trace := by
  let L := (traceLinearMap n ℂ ℂ).comp (LinearMap.mul ℂ (Matrix n n ℂ) ρ)
  have hL (M : Matrix n n ℂ) (hM : 0 ≤ M) : 0 ≤ L M := by
    change 0 ≤ (ρ * M).trace
    obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
    rw [← trace_mul_cycle C M (star C)]
    exact ((nonneg_iff_posSemidef.mp hM).mul_mul_conjTranspose_same C).trace_nonneg
  refine ⟨PositiveLinearMap.mk₀ L hL, ?_, fun _ ↦ rfl⟩
  change (ρ * 1).trace = 1
  rwa [mul_one]

/-- **Computational-basis probabilities of a density matrix.** The real diagonal entries of a
positive semidefinite complex matrix of trace one form a probability distribution. -/
theorem PosSemidef.diagonal_isDist (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsDist (fun i => (ρ i i).re) := by
  classical
  constructor
  · intro i
    exact (Complex.nonneg_iff.mp hρ.diag_nonneg).1
  · have h := congrArg Complex.re htr
    simpa [Matrix.trace] using h

/-- **Tensor products of density matrices.** The Kronecker product of two positive
semidefinite complex matrices of trace one is positive semidefinite and has trace one. -/
theorem density_tensor_product {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htrA : A.trace = 1) (htrB : B.trace = 1) :
    (A ⊗ₖ B).PosSemidef ∧ (A ⊗ₖ B).trace = 1 := by
  classical
  refine ⟨hA.kronecker hB, ?_⟩
  rw [Matrix.trace_kronecker, htrA, htrB, one_mul]

end Matrix
