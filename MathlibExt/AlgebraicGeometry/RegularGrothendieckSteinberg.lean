/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import MathlibExt.LinearAlgebra.HermitianFlags
public import MathlibExt.AlgebraicGeometry.BettiFunctoriality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.LinearAlgebra.Matrix.PosDef
/-!
# Actual regular type A1 Grothendieck--Steinberg geometry

The base is the actual open locus of complex 2×2 matrices with nonzero
characteristic discriminant. The spectral cover is the quadratic
characteristic-root incidence. Its other-eigenvalue deck homeomorphism,
absence of fixed points, nonempty fibres and two-graph Steinberg decomposition
are proved. The finite Steinberg convolution sums over those two actual
fibre points; its reflection kernel squares to the diagonal kernel.

The Grothendieck eigenline incidence uses actual Hermitian rank-one flag
projectors satisfying A P = λ P, for arbitrary regular-semisimple A.
The normalized inverse formula first forms the algebraic spectral idempotent
Q and then the Hermitian eigenline projector Q Q* / tr(Q Q*). The matrix A
may be non-normal; its eigenline projector is the Hermitian object.

The coefficient sheaf and bounded-below derived direct image are actual
rational-sheaf pushforwards. The deck endomorphism uses the actual normalized
coefficient-unit map and the literal equality of composite pushforwards.
No full nilpotent Springer, perverse extension or Satake theory is asserted.

Reference: Chriss--Ginzburg, *Representation Theory and Complex Geometry*,
Chapter 3, Grothendieck resolution and regular Weyl/Steinberg correspondences.
V. Ginzburg, https://arxiv.org/abs/math/9802004v3, §9, Proposition 9.3,
printed pp.34--35, supplies the regular Grothendieck/Weyl-cover statement.
Mathlib characteristic polynomials, algebraic closedness and quadratic-root
primitives are reused and not requested as new statements.

`eigenlineSpectralRealization` builds the comparison: the forward map forgets the flag, and the
inverse sends a point of the spectral cover to the flag whose rank-one projector is
`orthogonalProjector`. That projector is Hermitian, idempotent, of trace one and an eigenline
projector; any other such projector for the same eigenvalue equals it, because the spectral
idempotent fixes it and its difference with `orthogonalProjector` is a Hermitian idempotent of
trace zero.
-/

@[expose] public noncomputable section
namespace MathlibExt.AlgebraicGeometry.RegularGrothendieckSteinberg
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.LinearAlgebra.HermitianFlags
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.BettiFunctoriality
attribute [local instance] HasDerivedCategory.standard
open scoped BigOperators

def discriminant (A : Mat 2) : ℂ := A.trace ^ 2 - 4 * A.det
abbrev RegularMatrix := {A : Mat 2 // discriminant A ≠ 0}
abbrev regularSpace : TopCat.{0} := TopCat.of RegularMatrix

def quadratic (A : Mat 2) (z : ℂ) := z ^ 2 - A.trace * z + A.det

theorem determinant_quadratic (A : Mat 2) (z : ℂ) :
    (A - z • (1 : Mat 2)).det = quadratic A z := by
  simp only [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diag, Fin.isValue,
    (show (0 : Fin 2) ≠ 1 from by decide), (show (1 : Fin 2) ≠ 0 from by decide),
    ite_true, ite_false,
    smul_eq_mul, mul_one, mul_zero, sub_zero, quadratic]
  ring

theorem quadratic_charpoly (A : Mat 2) (z : ℂ) :
    A.charpoly.eval z = quadratic A z := by
  simp [Matrix.charpoly_fin_two, quadratic]

abbrev SpectralCover := {p : RegularMatrix × ℂ // quadratic p.1.val p.2 = 0}
abbrev spectralSpace : TopCat.{0} := TopCat.of SpectralCover

def spectralProjection : spectralSpace ⟶ regularSpace :=
  TopCat.ofHom ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

theorem other_root (A : Mat 2) (z : ℂ) (h : quadratic A z = 0) :
    quadratic A (A.trace - z) = 0 := by
  calc quadratic A (A.trace - z) = quadratic A z := by unfold quadratic; ring
       _ = 0 := h

theorem discriminant_square (s : SpectralCover) :
    discriminant s.val.1.val = (s.val.1.val.trace - 2 * s.val.2) ^ 2 := by
  calc
    discriminant s.val.1.val = (s.val.1.val.trace - 2 * s.val.2) ^ 2 -
        4 * quadratic s.val.1.val s.val.2 := by unfold discriminant quadratic; ring
    _ = (s.val.1.val.trace - 2 * s.val.2) ^ 2 := by rw [s.property]; ring

def deck (s : SpectralCover) : SpectralCover :=
  ⟨(s.val.1, s.val.1.val.trace - s.val.2), other_root _ _ s.property⟩

theorem deck_involution (s : SpectralCover) : deck (deck s) = s := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change s.val.1.val.trace - (s.val.1.val.trace - s.val.2) = s.val.2
  ring

theorem deck_no_fixed (s : SpectralCover) : deck s ≠ s := by
  intro h
  have hz := congrArg (fun p : SpectralCover => p.val.2) h
  have h0 : s.val.1.val.trace - 2 * s.val.2 = 0 := by
    calc s.val.1.val.trace - 2 * s.val.2 =
         (s.val.1.val.trace - s.val.2) - s.val.2 := by ring
         _ = 0 := by rw [show s.val.1.val.trace - s.val.2 = s.val.2 from hz]; ring
  apply s.val.1.property
  rw [discriminant_square s, h0]
  simp

theorem trace_continuous : Continuous fun A : Mat 2 => A.trace := by
  change Continuous (fun A : Mat 2 => ∑ i : Fin 2, A i i)
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp (continuous_apply i))

def deckHomeomorph : SpectralCover ≃ₜ SpectralCover where
  toFun := deck
  invFun := deck
  left_inv := deck_involution
  right_inv := deck_involution
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((trace_continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub
          (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((trace_continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).sub
          (continuous_snd.comp continuous_subtype_val)))

theorem roots_two (A : RegularMatrix) (z w : ℂ)
    (hz : quadratic A.val z = 0) (hw : quadratic A.val w = 0) :
    w = z ∨ w = A.val.trace - z := by
  have hf : (w - z) * (w - (A.val.trace - z)) = 0 := by
    calc (w - z) * (w - (A.val.trace - z)) =
          quadratic A.val w - quadratic A.val z := by unfold quadratic; ring
         _ = 0 := by rw [hw, hz]; ring
  simpa only [sub_eq_zero] using mul_eq_zero.mp hf

abbrev SpectralSteinberg :=
  {p : SpectralCover × SpectralCover // p.1.val.1 = p.2.val.1}

theorem steinberg_two_graphs (p : SpectralSteinberg) :
    p.val.2 = p.val.1 ∨ p.val.2 = deck p.val.1 := by
  have hroot : quadratic p.val.1.val.1.val p.val.2.val.2 = 0 :=
    p.property.symm ▸ p.val.2.property
  rcases roots_two p.val.1.val.1 _ _ p.val.1.property hroot with h | h
  · left; apply Subtype.ext; exact Prod.ext p.property.symm h
  · right; apply Subtype.ext; exact Prod.ext p.property.symm h

theorem spectral_fibre_nonempty (A : RegularMatrix) :
    ∃ z : ℂ, quadratic A.val z = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A.val.charpoly (by
    rw [Matrix.charpoly_degree_eq_dim]
    norm_num)
  refine ⟨z, ?_⟩
  change A.val.charpoly.eval z = 0 at hz
  rwa [quadratic_charpoly] at hz

abbrev SteinbergKernel := SpectralSteinberg → ℚ

def diagonalPair (s : SpectralCover) : SpectralSteinberg := ⟨(s, s), rfl⟩
def deckPair (s : SpectralCover) : SpectralSteinberg := ⟨(s, deck s), rfl⟩
def turnFirst (p : SpectralSteinberg) : SpectralSteinberg :=
  ⟨(deck p.val.1, p.val.2), p.property⟩

def convolution (k l : SteinbergKernel) (p : SpectralSteinberg) : ℚ :=
  k (diagonalPair p.val.1) * l p + k (deckPair p.val.1) * l (turnFirst p)

def diagonalKernel : SteinbergKernel := by
  classical
  exact fun p => if p.val.2 = p.val.1 then 1 else 0

def reflectionKernel : SteinbergKernel := by
  classical
  exact fun p => if p.val.2 = deck p.val.1 then 1 else 0

theorem reflection_square : convolution reflectionKernel reflectionKernel = diagonalKernel := by
  classical
  funext p
  rcases p with ⟨⟨x, y⟩, h⟩
  have hc := steinberg_two_graphs ⟨(x, y), h⟩
  change y = x ∨ y = deck x at hc
  rcases hc with hd | ht
  · subst y
    simp [convolution, diagonalKernel, reflectionKernel, diagonalPair, deckPair, turnFirst,
      deck_involution, Ne.symm (deck_no_fixed x)]
  · subst y
    simp [convolution, diagonalKernel, reflectionKernel, diagonalPair, deckPair, turnFirst,
      deck_involution, deck_no_fixed, Ne.symm (deck_no_fixed x)]

def spectralIdempotent (s : SpectralCover) : Mat 2 :=
  (2 * s.val.2 - s.val.1.val.trace)⁻¹ •
    (s.val.1.val - (s.val.1.val.trace - s.val.2) • (1 : Mat 2))

def orthogonalProjector (s : SpectralCover) : Mat 2 :=
  ((spectralIdempotent s * (spectralIdempotent s).conjTranspose).trace)⁻¹ •
    (spectralIdempotent s * (spectralIdempotent s).conjTranspose)

abbrev EigenIncidence :=
  {p : SpectralCover × Flag 2 // p.1.val.1.val * p.2.val 1 = p.1.val.2 • p.2.val 1}
abbrev eigenSpace : TopCat.{0} := TopCat.of EigenIncidence

def eigenProjection : eigenSpace ⟶ spectralSpace :=
  TopCat.ofHom ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

theorem eigenvalue_recovery (p : EigenIncidence) :
    (p.val.1.val.1.val * p.val.2.val 1).trace = p.val.1.val.2 := by
  rw [p.property, Matrix.trace_smul]
  simp [p.val.2.property.trace]

abbrev EigenSteinberg :=
  {p : EigenIncidence × EigenIncidence // p.1.val.1.val.1 = p.2.val.1.val.1}

def eigenSteinbergProjection (p : EigenSteinberg) : SpectralSteinberg :=
  ⟨(p.val.1.val.1, p.val.2.val.1), p.property⟩

structure EigenlineSpectralComparison where
  homeomorphism : EigenIncidence ≃ₜ SpectralCover
  forward : ∀ p : EigenIncidence, homeomorphism p = p.val.1
  inverse_projector : ∀ s : SpectralCover,
    (homeomorphism.symm s).val.2.val 1 = orthogonalProjector s

abbrev spectralLocalSystem : RationalSheaf regularSpace :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) spectralProjection).obj
    (rationalConstantSheaf spectralSpace)

/-- The direct image along the spectral cover is additive. This restates
`ConstructibleComplexes.pushforward_additive` for this concrete map, where instance
search does not find the generic instance under Lean v4.36. -/
instance spectralPushforwardAdditive :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) spectralProjection).Additive :=
  MathlibExt.AlgebraicGeometry.ConstructibleComplexes.pushforward_additive ℚ _

abbrev spectralDerived : RationalDerived regularSpace :=
  DerivedCategory.Plus.ι.obj
    (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) spectralProjection).rightDerivedFunctorPlus).obj
      ((DerivedCategory.Plus.singleFunctor (RationalSheaf spectralSpace) 0).obj
        (rationalConstantSheaf spectralSpace)))

def deckMap : spectralSpace ⟶ spectralSpace :=
  TopCat.ofHom ⟨deck, deckHomeomorph.continuous_toFun⟩

theorem deck_over : deckMap ≫ spectralProjection = spectralProjection := by ext p; rfl

def sheafReflection : spectralLocalSystem ⟶ spectralLocalSystem :=
  (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) spectralProjection).map (unitPushforward deckMap) ≫
    eqToHom (by
      change (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) (deckMap ≫ spectralProjection)).obj
        (rationalConstantSheaf spectralSpace) = spectralLocalSystem
      rw [deck_over])


def eigenDeck (H : EigenlineSpectralComparison) : EigenIncidence ≃ₜ EigenIncidence :=
  (H.homeomorphism.trans deckHomeomorph).trans H.homeomorphism.symm

theorem eigenDeck_projector (H : EigenlineSpectralComparison) (p : EigenIncidence) :
    (eigenDeck H p).val.2.val 1 = orthogonalProjector (deck p.val.1) := by
  change (H.homeomorphism.symm (deck (H.homeomorphism p))).val.2.val 1 = _
  rw [H.forward, H.inverse_projector]

open scoped ComplexOrder Matrix

private theorem two_root_ne (s : SpectralCover) : 2 * s.val.2 - s.val.1.val.trace ≠ 0 := by
  intro h
  apply s.val.1.property
  rw [discriminant_square s]
  have : s.val.1.val.trace - 2 * s.val.2 = 0 := by linear_combination -h
  rw [this]
  ring

private theorem mul_self_fin_two (M : Mat 2) : M * M = M.trace • M - M.det • (1 : Mat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, sub_zero] <;> ring

private theorem det_eq_root_mul (s : SpectralCover) :
    s.val.1.val.det = s.val.2 * (s.val.1.val.trace - s.val.2) := by
  have hq := s.property
  unfold quadratic at hq
  linear_combination hq

private theorem mul_spectralIdempotent (s : SpectralCover) :
    s.val.1.val * spectralIdempotent s = s.val.2 • spectralIdempotent s := by
  unfold spectralIdempotent
  rw [Matrix.mul_smul, smul_comm s.val.2 (2 * s.val.2 - s.val.1.val.trace)⁻¹]
  congr 1
  rw [Matrix.mul_sub, mul_self_fin_two, Matrix.mul_smul, Matrix.mul_one, det_eq_root_mul,
    smul_sub, smul_smul, sub_right_comm, ← sub_smul,
    show s.val.1.val.trace - (s.val.1.val.trace - s.val.2) = s.val.2 by ring]

private theorem spectralIdempotent_mul (s : SpectralCover) :
    spectralIdempotent s * s.val.1.val = s.val.2 • spectralIdempotent s := by
  unfold spectralIdempotent
  rw [Matrix.smul_mul, smul_comm s.val.2 (2 * s.val.2 - s.val.1.val.trace)⁻¹]
  congr 1
  rw [Matrix.sub_mul, mul_self_fin_two, Matrix.smul_mul, Matrix.one_mul, det_eq_root_mul,
    smul_sub, smul_smul, sub_right_comm, ← sub_smul,
    show s.val.1.val.trace - (s.val.1.val.trace - s.val.2) = s.val.2 by ring]

private theorem trace_spectralIdempotent (s : SpectralCover) :
    (spectralIdempotent s).trace = 1 := by
  have h := two_root_ne s
  unfold spectralIdempotent
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  field_simp
  push_cast
  ring

private theorem spectralIdempotent_mul_self (s : SpectralCover) :
    spectralIdempotent s * spectralIdempotent s = spectralIdempotent s := by
  have h := two_root_ne s
  have hAQ := mul_spectralIdempotent s
  conv_lhs => arg 1; unfold spectralIdempotent
  rw [Matrix.smul_mul, Matrix.sub_mul, hAQ, Matrix.smul_mul, Matrix.one_mul, ← sub_smul, smul_smul]
  convert one_smul ℂ (spectralIdempotent s) using 2
  field_simp
  ring

private theorem det_spectralIdempotent (s : SpectralCover) : (spectralIdempotent s).det = 0 := by
  have h := mul_self_fin_two (spectralIdempotent s)
  rw [spectralIdempotent_mul_self, trace_spectralIdempotent, one_smul] at h
  have h1 : (spectralIdempotent s).det • (1 : Mat 2) = 0 := by
    have := congrArg (fun M => spectralIdempotent s - M) h
    simpa using this.symm
  have := congrFun (congrFun h1 0) 0
  simpa using this

private theorem spectralIdempotent_ne_zero (s : SpectralCover) : spectralIdempotent s ≠ 0 := by
  intro h
  have := trace_spectralIdempotent s
  rw [h, Matrix.trace_zero] at this
  exact zero_ne_one this

private theorem gram_trace_ne (s : SpectralCover) :
    (spectralIdempotent s * (spectralIdempotent s)ᴴ).trace ≠ 0 := by
  intro h
  apply spectralIdempotent_ne_zero s
  have h' : ((spectralIdempotent s)ᴴᴴ * (spectralIdempotent s)ᴴ).trace = 0 := by
    rwa [Matrix.conjTranspose_conjTranspose]
  have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h'
  simpa using congrArg Matrix.conjTranspose this

private theorem gram_conjTranspose (Q : Mat 2) : (Q * Qᴴ)ᴴ = Q * Qᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem gram_trace_star (Q : Mat 2) : star (Q * Qᴴ).trace = (Q * Qᴴ).trace := by
  rw [← Matrix.trace_conjTranspose, gram_conjTranspose]

private theorem gram_mul_self (s : SpectralCover) :
    (spectralIdempotent s * (spectralIdempotent s)ᴴ) *
        (spectralIdempotent s * (spectralIdempotent s)ᴴ) =
      (spectralIdempotent s * (spectralIdempotent s)ᴴ).trace •
        (spectralIdempotent s * (spectralIdempotent s)ᴴ) := by
  rw [mul_self_fin_two, Matrix.det_mul, Matrix.det_conjTranspose, det_spectralIdempotent]
  simp

private theorem gram_mul_spectralIdempotent (s : SpectralCover) :
    (spectralIdempotent s * (spectralIdempotent s)ᴴ) * spectralIdempotent s =
      (spectralIdempotent s * (spectralIdempotent s)ᴴ).trace • spectralIdempotent s := by
  set Q := spectralIdempotent s
  set t := (Q * Qᴴ).trace
  have hM : Q * Qᴴ * (Q * Qᴴ) = t • (Q * Qᴴ) := gram_mul_self s
  set N := Q * Qᴴ * Q - t • Q with hN
  have ht : star t = t := gram_trace_star Q
  have hNN : N * Nᴴ = 0 := by
    have hNh : Nᴴ = Qᴴ * Q * Qᴴ - t • Qᴴ := by
      rw [hN, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, ht, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hNh, hN]
    have h3 : Q * Qᴴ * Q * (Qᴴ * Q * Qᴴ) = t • (t • (Q * Qᴴ)) := by
      calc Q * Qᴴ * Q * (Qᴴ * Q * Qᴴ) = (Q * Qᴴ) * (Q * Qᴴ) * (Q * Qᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = t • (t • (Q * Qᴴ)) := by
              rw [hM, Matrix.smul_mul, hM]
    have h2 : Q * Qᴴ * Q * Qᴴ = t • (Q * Qᴴ) := by
      rw [← hM]; simp only [Matrix.mul_assoc]
    have h2' : Q * (Qᴴ * Q * Qᴴ) = t • (Q * Qᴴ) := by
      rw [← hM]; simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h3, h2, h2',
      smul_sub, smul_smul]
    abel
  have := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (show (Nᴴᴴ * Nᴴ).trace = 0 by rw [Matrix.conjTranspose_conjTranspose, hNN, Matrix.trace_zero])
  have hN0 : N = 0 := by simpa using congrArg Matrix.conjTranspose this
  exact sub_eq_zero.mp hN0

-- The projector Q Q* / tr(Q Q*) and its properties.
private theorem orthogonalProjector_conjTranspose (s : SpectralCover) :
    (orthogonalProjector s)ᴴ = orthogonalProjector s := by
  unfold orthogonalProjector
  rw [Matrix.conjTranspose_smul, gram_conjTranspose, star_inv₀, gram_trace_star]

private theorem orthogonalProjector_mul_self (s : SpectralCover) :
    orthogonalProjector s * orthogonalProjector s = orthogonalProjector s := by
  have ht := gram_trace_ne s
  have hM := gram_mul_self s
  have key : ∀ (M : Mat 2) (t : ℂ), t ≠ 0 → M * M = t • M → (t⁻¹ • M) * (t⁻¹ • M) = t⁻¹ • M := by
    intro M t ht hM
    rw [Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, smul_smul]
    congr 1
    field_simp
  exact key _ _ ht hM

private theorem trace_orthogonalProjector (s : SpectralCover) :
    (orthogonalProjector s).trace = 1 := by
  have ht := gram_trace_ne s
  unfold orthogonalProjector
  rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]

private theorem mul_orthogonalProjector (s : SpectralCover) :
    s.val.1.val * orthogonalProjector s = s.val.2 • orthogonalProjector s := by
  unfold orthogonalProjector
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_spectralIdempotent, Matrix.smul_mul,
    smul_comm]

private theorem orthogonalProjector_mul_spectralIdempotent (s : SpectralCover) :
    orthogonalProjector s * spectralIdempotent s = spectralIdempotent s := by
  have ht := gram_trace_ne s
  unfold orthogonalProjector
  rw [Matrix.smul_mul, gram_mul_spectralIdempotent, smul_smul, inv_mul_cancel₀ ht, one_smul]

private theorem isFlagProjectors_of {P : Mat 2} (hh : Pᴴ = P) (hi : P * P = P)
    (ht : P.trace = 1) : IsFlagProjectors ![0, P, 1] where
  zero := rfl
  top := rfl
  hermitian := by
    intro i
    fin_cases i <;> simp [hh]
  idempotent := by
    intro i
    fin_cases i <;> simp [hi]
  trace := by
    intro i
    fin_cases i <;> simp [ht, Matrix.trace_one]
  nested := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hi]

private theorem isFlagProjectors_orthogonalProjector (s : SpectralCover) :
    IsFlagProjectors ![0, orthogonalProjector s, 1] :=
  isFlagProjectors_of (orthogonalProjector_conjTranspose s) (orthogonalProjector_mul_self s)
    (trace_orthogonalProjector s)

private theorem eq_orthogonalProjector (s : SpectralCover) {P : Mat 2} (hh : Pᴴ = P)
    (hi : P * P = P) (ht : P.trace = 1) (he : s.val.1.val * P = s.val.2 • P) :
    P = orthogonalProjector s := by
  have hQP : spectralIdempotent s * P = P := by
    have h := two_root_ne s
    unfold spectralIdempotent
    rw [Matrix.smul_mul, Matrix.sub_mul, he, Matrix.smul_mul, Matrix.one_mul, ← sub_smul,
      smul_smul]
    convert one_smul ℂ P using 2
    field_simp
    ring
  have hRP : orthogonalProjector s * P = P := by
    rw [← hQP, ← Matrix.mul_assoc, orthogonalProjector_mul_spectralIdempotent]
  have hPR : P * orthogonalProjector s = P := by
    have := congrArg Matrix.conjTranspose hRP
    rwa [Matrix.conjTranspose_mul, hh, orthogonalProjector_conjTranspose] at this
  have hDh : (orthogonalProjector s - P)ᴴ = orthogonalProjector s - P := by
    rw [Matrix.conjTranspose_sub, hh, orthogonalProjector_conjTranspose]
  have hDD : (orthogonalProjector s - P) * (orthogonalProjector s - P) =
      orthogonalProjector s - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, orthogonalProjector_mul_self, hRP, hPR, hi]
    abel
  have hDt : (orthogonalProjector s - P).trace = 0 := by
    rw [Matrix.trace_sub, trace_orthogonalProjector, ht, sub_self]
  have h0 : ((orthogonalProjector s - P)ᴴᴴ * (orthogonalProjector s - P)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_conjTranspose, hDh, hDD, hDt]
  have hD := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  rw [hDh] at hD
  exact (sub_eq_zero.mp hD).symm

private theorem flag_eq_two (F : Flag 2) : F.val = ![0, F.val 1, 1] := by
  funext i
  fin_cases i
  · exact F.property.zero
  · rfl
  · exact F.property.top

private theorem continuous_spectralIdempotent : Continuous spectralIdempotent := by
  have hA : Continuous fun s : SpectralCover => s.val.1.val :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hl : Continuous fun s : SpectralCover => s.val.2 :=
    continuous_snd.comp continuous_subtype_val
  have htr : Continuous fun s : SpectralCover => s.val.1.val.trace := trace_continuous.comp hA
  change Continuous fun s : SpectralCover => (2 * s.val.2 - s.val.1.val.trace)⁻¹ •
    (s.val.1.val - (s.val.1.val.trace - s.val.2) • (1 : Mat 2))
  exact (((continuous_const.mul hl).sub htr).inv₀ fun s => two_root_ne s).smul
    (hA.sub ((htr.sub hl).smul continuous_const))

private theorem continuous_orthogonalProjector : Continuous orthogonalProjector := by
  have hQ := continuous_spectralIdempotent
  have hM : Continuous fun s => spectralIdempotent s * (spectralIdempotent s)ᴴ :=
    hQ.matrix_mul hQ.matrix_conjTranspose
  change Continuous fun s => ((spectralIdempotent s * (spectralIdempotent s)ᴴ).trace)⁻¹ •
    (spectralIdempotent s * (spectralIdempotent s)ᴴ)
  exact ((trace_continuous.comp hM).inv₀ fun s => gram_trace_ne s).smul hM

private theorem continuous_eigenlineOf : Continuous fun s : SpectralCover =>
    (⟨(s, ⟨![0, orthogonalProjector s, 1], isFlagProjectors_orthogonalProjector s⟩),
      mul_orthogonalProjector s⟩ : EigenIncidence) := by
  apply Continuous.subtype_mk
  refine continuous_id.prodMk ?_
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_orthogonalProjector
  · exact continuous_const

private theorem eigenlineOf_left (p : EigenIncidence) :
    (⟨(p.val.1, ⟨![0, orthogonalProjector p.val.1, 1],
      isFlagProjectors_orthogonalProjector p.val.1⟩), mul_orthogonalProjector p.val.1⟩ :
        EigenIncidence) = p := by
  obtain ⟨⟨s, F⟩, hF⟩ := p
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change ![0, orthogonalProjector s, 1] = F.val
  rw [flag_eq_two F, ← eq_orthogonalProjector s (F.property.hermitian 1) (F.property.idempotent 1)
    (by simpa using F.property.trace 1) hF]

end MathlibExt.AlgebraicGeometry.RegularGrothendieckSteinberg

namespace WantedExt.AlgebraicGeometry.RegularGrothendieckSteinbergWanted

open MathlibExt.AlgebraicGeometry.RegularGrothendieckSteinberg

/-- **Eigenline incidence of regular 2×2 matrices and the spectral cover.** Let $\mathcal{S}$ be
the spectral cover, the pairs $(A, \lambda)$ of a complex $2 \times 2$ matrix $A$ with
$(\operatorname{tr} A)^2 - 4 \det A \ne 0$ and a root $\lambda$ of its characteristic polynomial,
and $\mathcal{E}$ the eigenline incidence, the triples $(A, \lambda, F)$ with
$(A, \lambda) \in \mathcal{S}$ and $F$ a complete flag of $\mathbb{C}^2$, given by Hermitian
projectors, whose rank-one projector $P$ satisfies $A P = \lambda P$. Then there is a homeomorphism
$\mathcal{E} \cong \mathcal{S}$ that sends $(A, \lambda, F)$ to $(A, \lambda)$, and whose inverse
sends $(A, \lambda)$ to the flag with rank-one projector $Q Q^* / \operatorname{tr}(Q Q^*)$, where
$Q = (2 \lambda - \operatorname{tr} A)^{-1} (A - (\operatorname{tr} A - \lambda) I)$. -/
def eigenlineSpectralRealization : EigenlineSpectralComparison where
  homeomorphism :=
    { toFun := fun p => p.val.1
      invFun := fun s => ⟨(s, ⟨![0, orthogonalProjector s, 1],
        by exact isFlagProjectors_orthogonalProjector s⟩), by exact mul_orthogonalProjector s⟩
      left_inv := by exact eigenlineOf_left
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := by exact continuous_eigenlineOf }
  forward := fun _ => rfl
  inverse_projector := fun _ => rfl

end WantedExt.AlgebraicGeometry.RegularGrothendieckSteinbergWanted
