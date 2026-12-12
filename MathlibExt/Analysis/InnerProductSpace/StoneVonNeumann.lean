/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Stone–von Neumann theorem for one-dimensional Weyl systems

A strongly continuous one-dimensional Weyl representation (in units with $\hbar = 1$) on a
complex Hilbert space `H` consists of two strongly continuous one-parameter unitary groups
`U, V : ℝ → (H ≃ₗᵢ[ℂ] H)` obeying the Weyl canonical commutation relation
$$
U(a)\, V(b) = e^{-i a b}\, V(b)\, U(a) \qquad (a, b \in \mathbb{R}).
$$
Rescaling $a \mapsto a / \hbar$ recovers the convention $e^{-iab/\hbar}$ for any $\hbar > 0$.
The Schrödinger wave-mechanics representation acts on $L^2(\mathbb{R}, \mathbb{C})$ by
$(U_S(a)\psi)(x) = e^{i a x}\psi(x)$ and $(V_S(b)\psi)(x) = \psi(x + b)$.

Following von Neumann's 1931 proof, we construct the integrated Gaussian Weyl projection
$$
P_0 v = \frac{1}{2\pi} \iint_{\mathbb{R}^2} e^{-(a^2 + b^2)/4}\, W(a, b)\, v\, da\, db,
$$
where $W(a, b) = e^{iab/2} U(a) V(b)$, prove $P_0^* = P_0$,
$P_0 W(c, d) P_0 = e^{-(c^2 + d^2)/4} P_0$, $P_0^2 = P_0$, and $P_0 \ne 0$ for every nontrivial
Hilbert space $H$ (via iterated 1D Fourier inversion), prove irreducibility of the Schrödinger
representation, and deduce the **Stone–von Neumann theorem**: every irreducible strongly
continuous Weyl representation on a nontrivial complex Hilbert space $H$ is unitarily equivalent
to the Schrödinger representation on $L^2(\mathbb{R}, \mathbb{C})$. In particular, any two
irreducible strongly continuous 1D Weyl representations are unitarily equivalent, establishing
representation-theoretic uniqueness unifying wave and matrix mechanics.

## References

- J. von Neumann, "Die Eindeutigkeit der Schrödingerschen Operatoren", *Mathematische Annalen*
  104 (1931), 570–578.
- B. C. Hall, *Quantum Theory for Mathematicians*, Springer (2013), Chapter 14 (Theorem 14.8).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton University Press (1989),
  Chapter 1 (Theorem 1.50).
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Theorem VIII.14.
-/

@[expose] public section

open Complex Filter MeasureTheory SchwartzMap Topology InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Real FourierTransform

namespace MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann

/-!

## A. Weyl representations and symmetric Weyl operators

-/

/-- **A strongly continuous 1D Weyl representation** (normalized to $\hbar = 1$) on a complex
Hilbert space `H`: two strongly continuous one-parameter unitary groups
$U, V : \mathbb{R} \to (H \simeq_{\ell i} H)$ satisfying the Weyl canonical commutation relation
$U(a)\,V(b) = e^{-i a b}\,V(b)\,U(a)$ for all $a, b \in \mathbb{R}$. -/
structure WeylRep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Position-exponent unitary group $U(a) = e^{iaQ}$. -/
  U : ℝ → (H ≃ₗᵢ[ℂ] H)
  /-- Momentum-exponent unitary group $V(b) = e^{ibP}$. -/
  V : ℝ → (H ≃ₗᵢ[ℂ] H)
  /-- Group identity for `U`. -/
  U_zero : ∀ v, U 0 v = v
  /-- Group law for `U`. -/
  U_add : ∀ a b v, U (a + b) v = U a (U b v)
  /-- Group identity for `V`. -/
  V_zero : ∀ v, V 0 v = v
  /-- Group law for `V`. -/
  V_add : ∀ a b v, V (a + b) v = V a (V b v)
  /-- Strong continuity of `U`. -/
  continuous_U : ∀ v, Continuous (fun a => U a v)
  /-- Strong continuity of `V`. -/
  continuous_V : ∀ v, Continuous (fun b => V b v)
  /-- The Weyl canonical commutation relation: $U(a) V(b) = e^{-iab} V(b) U(a)$. -/
  weyl_ccr : ∀ a b v, U a (V b v) = Complex.exp (-I * (a : ℂ) * (b : ℂ)) • V b (U a v)

/-- **Unitary equivalence of Weyl representations.** A unitary isomorphism
`T : H₁ ≃ₗᵢ[ℂ] H₂` intertwining both unitary groups: $T U_1(a) = U_2(a) T$ and
$T V_1(b) = V_2(b) T$ for all $a, b \in \mathbb{R}$. -/
structure WeylEquiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ₁ : WeylRep H₁) (ρ₂ : WeylRep H₂) where
  /-- The underlying unitary isomorphism. -/
  toLinearIsometryEquiv : H₁ ≃ₗᵢ[ℂ] H₂
  /-- Intertwining with `U`. -/
  map_U : ∀ a v, toLinearIsometryEquiv (ρ₁.U a v) = ρ₂.U a (toLinearIsometryEquiv v)
  /-- Intertwining with `V`. -/
  map_V : ∀ b v, toLinearIsometryEquiv (ρ₁.V b v) = ρ₂.V b (toLinearIsometryEquiv v)

/-- Symmetry of unitary equivalence of Weyl representations. -/
noncomputable def WeylEquiv.symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ρ₁ : WeylRep H₁} {ρ₂ : WeylRep H₂} (e : WeylEquiv ρ₁ ρ₂) : WeylEquiv ρ₂ ρ₁ where
  toLinearIsometryEquiv := e.toLinearIsometryEquiv.symm
  map_U a v := by
    apply e.toLinearIsometryEquiv.injective
    rw [e.map_U, e.toLinearIsometryEquiv.apply_symm_apply, e.toLinearIsometryEquiv.apply_symm_apply]
  map_V b v := by
    apply e.toLinearIsometryEquiv.injective
    rw [e.map_V, e.toLinearIsometryEquiv.apply_symm_apply, e.toLinearIsometryEquiv.apply_symm_apply]

/-- Transitivity of unitary equivalence of Weyl representations. -/
noncomputable def WeylEquiv.trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {ρ₁ : WeylRep H₁} {ρ₂ : WeylRep H₂} {ρ₃ : WeylRep H₃}
    (e₁ : WeylEquiv ρ₁ ρ₂) (e₂ : WeylEquiv ρ₂ ρ₃) : WeylEquiv ρ₁ ρ₃ where
  toLinearIsometryEquiv := e₁.toLinearIsometryEquiv.trans e₂.toLinearIsometryEquiv
  map_U a v := by simp [e₁.map_U, e₂.map_U]
  map_V b v := by simp [e₁.map_V, e₂.map_V]

namespace WeylRep


/-- Reversed Weyl commutation relation: $V(b) U(a) = e^{iab} U(a) V(b)$. -/
lemma V_U {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) :
    ρ.V b (ρ.U a v) = Complex.exp (I * (a : ℂ) * (b : ℂ)) • ρ.U a (ρ.V b v) := by
  rw [ρ.weyl_ccr a b v, smul_smul, ← Complex.exp_add]
  have h0 : I * (a : ℂ) * (b : ℂ) + -I * (a : ℂ) * (b : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Inverse of `U a` is `U (-a)`. -/
lemma U_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a : ℝ) (v : H) : (ρ.U a).symm v = ρ.U (-a) v := by
  apply (ρ.U a).injective
  rw [(ρ.U a).apply_symm_apply, ← ρ.U_add, add_neg_cancel, ρ.U_zero]

/-- Inverse of `V b` is `V (-b)`. -/
lemma V_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (b : ℝ) (v : H) : (ρ.V b).symm v = ρ.V (-b) v := by
  apply (ρ.V b).injective
  rw [(ρ.V b).apply_symm_apply, ← ρ.V_add, add_neg_cancel, ρ.V_zero]

/-- **Symmetric Weyl operator** $W(a, b) = e^{iab/2} U(a) V(b)$ as a unitary operator on `H`. -/
noncomputable def W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun v := Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v)
  invFun v := Complex.exp (I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2) • ρ.U (-a) (ρ.V (-b) v)
  map_add' u v := by simp only [map_add, smul_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, map_smul]
    exact smul_comm _ _ _
  left_inv v := by
    simp only [map_smul, smul_smul]
    rw [ρ.V_U a (-b), map_smul, smul_smul, ← ρ.U_add, neg_add_cancel, ρ.U_zero,
      ← ρ.V_add, neg_add_cancel, ρ.V_zero, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2 + I * (a : ℂ) * (b : ℂ) / 2 +
        I * (a : ℂ) * ((-b : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  right_inv v := by
    simp only [map_smul, smul_smul]
    rw [ρ.V_U (-a) b, map_smul, smul_smul, ← ρ.U_add, add_neg_cancel, ρ.U_zero,
      ← ρ.V_add, add_neg_cancel, ρ.V_zero, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : I * (a : ℂ) * (b : ℂ) / 2 + I * ((-a : ℝ) : ℂ) * ((-b : ℝ) : ℂ) / 2 +
        I * ((-a : ℝ) : ℂ) * (b : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  norm_map' v := by
    change ‖Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v)‖ = ‖v‖
    have h1 : ‖Complex.exp (I * (a : ℂ) * (b : ℂ) / 2)‖ = 1 := by
      have heq : I * (a : ℂ) * (b : ℂ) / 2 = (((a * b / 2 : ℝ) : ℂ) * I) := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_smul, h1, one_mul, (ρ.U a).norm_map, (ρ.V b).norm_map]

lemma W_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) :
    ρ.W a b v = Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) • ρ.U a (ρ.V b v) :=
  rfl

@[simp]
lemma W_zero_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : ρ.W 0 0 v = v := by
  simp [W_apply, ρ.V_zero, ρ.U_zero]

@[simp]
lemma W_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a : ℝ) (v : H) : ρ.W a 0 v = ρ.U a v := by
  simp [W_apply, ρ.V_zero]

@[simp]
lemma W_zero_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (b : ℝ) (v : H) : ρ.W 0 b v = ρ.V b v := by
  simp [W_apply, ρ.U_zero]

/-- **Weyl multiplication law:**
$W(a, b) W(c, d) = e^{i(bc - ad)/2} W(a + c, b + d)$. -/
theorem W_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b c d : ℝ) (v : H) :
    ρ.W a b (ρ.W c d v) =
      Complex.exp (I * (((b * c - a * d : ℝ) : ℂ) / 2)) • ρ.W (a + c) (b + d) v := by
  simp only [W_apply, map_smul, smul_smul]
  rw [ρ.V_U c b, map_smul, smul_smul, ← ρ.U_add, ← ρ.V_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Inverse of `W a b` is `W (-a) (-b)`. -/
lemma W_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (v : H) : (ρ.W a b).symm v = ρ.W (-a) (-b) v :=
  rfl

/-- Adjoint identity for `W`: $\langle u, W(a, b) v \rangle = \langle W(-a, -b) u, v \rangle$. -/
lemma inner_W_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (u v : H) :
    ⟪u, ρ.W a b v⟫_ℂ = ⟪ρ.W (-a) (-b) u, v⟫_ℂ := by
  rw [← (ρ.W a b).symm.inner_map_map, (ρ.W a b).symm_apply_apply, W_symm]

/-- Adjoint identity moving `W` from the left slot to the right slot. -/
lemma inner_W_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (a b : ℝ) (u v : H) :
    ⟪ρ.W a b u, v⟫_ℂ = ⟪u, ρ.W (-a) (-b) v⟫_ℂ := by
  simpa using (ρ.inner_W_right (-a) (-b) u v).symm

/-- Conjugation identity for `W`:
$W(x, y) W(a, b) W(-x, -y) = e^{i(ay - bx)} W(a, b)$. -/
lemma W_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (x y a b : ℝ) (v : H) :
    ρ.W x y (ρ.W a b (ρ.W (-x) (-y) v)) =
      Complex.exp (I * ((a * y - b * x : ℝ) : ℂ)) • ρ.W a b v := by
  rw [ρ.W_mul a b, map_smul, ρ.W_mul, smul_smul, ← Complex.exp_add]
  have ha : x + (a + -x) = a := by ring
  have hb : y + (b + -y) = b := by ring
  rw [ha, hb]
  congr 2
  push_cast
  ring

/-- Joint strong continuity of $(a, b) \mapsto W(a, b) v$. -/
lemma continuous_W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : Continuous (fun p : ℝ × ℝ => ρ.W p.1 p.2 v) := by
  have hUV : Continuous (fun p : ℝ × ℝ => ρ.U p.1 (ρ.V p.2 v)) := by
    rw [continuous_iff_continuousAt]
    intro ⟨a₀, b₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hU := Metric.continuousAt_iff.mp ((ρ.continuous_U (ρ.V b₀ v)).continuousAt (x := a₀))
      (ε / 2) (half_pos hε)
    have hV := Metric.continuousAt_iff.mp ((ρ.continuous_V v).continuousAt (x := b₀))
      (ε / 2) (half_pos hε)
    obtain ⟨δ₁, hδ₁, hU'⟩ := hU
    obtain ⟨δ₂, hδ₂, hV'⟩ := hV
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨a, b⟩ hdist
    have ha : dist a a₀ < δ₁ :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    have hb : dist b b₀ < δ₂ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    calc dist (ρ.U a (ρ.V b v)) (ρ.U a₀ (ρ.V b₀ v))
        ≤ dist (ρ.U a (ρ.V b v)) (ρ.U a (ρ.V b₀ v)) +
            dist (ρ.U a (ρ.V b₀ v)) (ρ.U a₀ (ρ.V b₀ v)) := dist_triangle _ _ _
      _ = dist (ρ.V b v) (ρ.V b₀ v) + dist (ρ.U a (ρ.V b₀ v)) (ρ.U a₀ (ρ.V b₀ v)) := by
            rw [(ρ.U a).dist_map]
      _ < ε / 2 + ε / 2 := add_lt_add (hV' hb) (hU' ha)
      _ = ε := add_halves ε
  have hexp : Continuous (fun p : ℝ × ℝ => Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ) / 2)) := by
    fun_prop
  exact hexp.smul hUV

/-- **Irreducibility of a Weyl representation.** `ρ` is irreducible if the only closed complex
subspaces of `H` invariant under all Weyl operators `W a b` are `⊥` and `⊤`. -/
def IsIrreducible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    (∀ a b : ℝ, ∀ v ∈ K, ρ.W a b v ∈ K) → K = ⊥ ∨ K = ⊤

/-!

## B. The von Neumann Gaussian projection $P_0$

-/

/-- Integrability of the real Gaussian weight $e^{-(a^2 + b^2)/4}$ on
$\mathbb{R} \times \mathbb{R}$. -/
private lemma integrable_gaussian_2d :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) (volume.prod volume) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4)) =
      fun p : ℝ × ℝ => Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) := by
    funext ⟨a, b⟩
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact h1.mul_prod h1

private lemma integrable_W_gaussian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) :
    Integrable (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v)
      (volume.prod volume) := by
  refine (integrable_gaussian_2d.mul_const ‖v‖).mono' ?_ ?_
  · have hcont : Continuous
        (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ)).smul (ρ.continuous_W v)
    exact hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun p => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      (ρ.W p.1 p.2).norm_map]

/-- **The von Neumann Gaussian projection** for a Weyl representation `ρ`:
$$
P_0 v = \frac{1}{2\pi} \iint_{\mathbb{R}^2} e^{-(a^2 + b^2)/4}\, W(a, b)\, v\, da\, db.
$$ -/
noncomputable def proj0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : H :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
    ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) • ρ.W p.1 p.2 v ∂(volume.prod volume)

lemma proj0_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) : ρ.proj0 (u + v) = ρ.proj0 u + ρ.proj0 v := by
  unfold proj0
  have h := integral_add (ρ.integrable_W_gaussian u) (ρ.integrable_W_gaussian v)
  simp only [map_add, smul_add] at h ⊢
  rw [h, smul_add]

lemma proj0_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (c : ℂ) (v : H) : ρ.proj0 (c • v) = c • ρ.proj0 v := by
  unfold proj0
  simp only [map_smul, smul_comm _ c]
  rw [integral_smul, smul_comm]

lemma inner_proj0_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) :
    ⟪u, ρ.proj0 v⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W p.1 p.2 v⟫_ℂ
        ∂(volume.prod volume) := by
  unfold proj0
  rw [inner_smul_right]
  congr 1
  have h := (innerSL ℂ u).integral_comp_comm (ρ.integrable_W_gaussian v)
  change (innerSL ℂ u) (∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) •
      ρ.W p.1 p.2 v ∂(volume.prod volume)) = _
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [innerSL_apply_apply, inner_smul_right]

/-- `proj0` is symmetric: $\langle u, P_0 v \rangle = \langle P_0 u, v \rangle$. -/
lemma inner_proj0_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (u v : H) : ⟪ρ.proj0 u, v⟫_ℂ = ⟪u, ρ.proj0 v⟫_ℂ := by
  rw [← inner_conj_symm, ρ.inner_proj0_right v u, ρ.inner_proj0_right u v, map_mul,
    map_inv₀, Complex.conj_ofReal]
  congr 1
  have hconj : starRingEnd ℂ
      (∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪v, ρ.W p.1 p.2 u⟫_ℂ
        ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W (-p.1) (-p.2) v⟫_ℂ
        ∂(volume.prod volume) := by
    have h1 := (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm
      (φ := fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪v, ρ.W p.1 p.2 u⟫_ℂ)
      (by
        have hi := (innerSL ℂ v).integrable_comp (ρ.integrable_W_gaussian u)
        simpa [inner_smul_right] using hi)
    change Complex.conjCLE.toContinuousLinearMap
        (∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) * ⟪v, ρ.W p.1 p.2 u⟫_ℂ
          ∂(volume.prod volume)) = _
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change starRingEnd ℂ _ = _
    rw [map_mul, Complex.conj_ofReal, inner_conj_symm, ρ.inner_W_left]
  rw [hconj]
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hme : MeasurableEmbedding (fun p : ℝ × ℝ => (-p.1, -p.2)) :=
    (Homeomorph.neg ℝ |>.prodCongr (Homeomorph.neg ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hme]
  refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => ?_)
  simp

/-- Helper 1D Gaussian integral arising in the proof of $P_0 W(c, d) P_0 = e^{-(c^2+d^2)/4} P_0$. -/
private lemma gaussian_convolution_1d (α β : ℝ) :
    ∫ a : ℝ, Complex.exp (-(a ^ 2 + (α - a) ^ 2 : ℝ) / 4 + I * (a : ℂ) * (β : ℂ) / 2) ∂volume =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (-((α ^ 2 + β ^ 2 : ℝ) : ℂ) / 8 + I * (α : ℂ) * (β : ℂ) / 4) := by
  have heq : (fun a : ℝ =>
      Complex.exp (-(a ^ 2 + (α - a) ^ 2 : ℝ) / 4 + I * (a : ℂ) * (β : ℂ) / 2)) =
      fun a : ℝ => Complex.exp ((-1 / 2 : ℂ) * (a : ℂ) ^ 2 +
        (((α : ℂ) + I * (β : ℂ)) / 2) * (a : ℂ) + (-((α : ℂ) ^ 2) / 4)) := by
    funext a
    congr 1
    push_cast
    ring
  rw [heq, integral_cexp_quadratic (by norm_num : (-1 / 2 : ℂ).re < 0)]
  have hpi : ((Real.pi : ℂ) / -(-1 / 2 : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / -(-1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, hhalf, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_eq_rpow]
  rw [hpi]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Fundamental von Neumann projection identity:**
$$
P_0 W(c, d) P_0 = e^{-(c^2 + d^2)/4} P_0
$$
for all $c, d \in \mathbb{R}$. -/
theorem proj0_W_proj0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (c d : ℝ) (v : H) :
    ρ.proj0 (ρ.W c d (ρ.proj0 v)) =
      (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) • ρ.proj0 v := by
  apply ext_inner_left ℂ
  intro u
  rw [ρ.inner_proj0_right, inner_smul_right, ρ.inner_proj0_right]
  have hinner_W : ∀ a b : ℝ,
      ⟪u, ρ.W a b (ρ.W c d (ρ.proj0 v))⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ q : ℝ × ℝ,
            (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) *
              ⟪u, ρ.W a b (ρ.W c d (ρ.W q.1 q.2 v))⟫_ℂ ∂(volume.prod volume) := by
    intro a b
    have h1 := ρ.inner_proj0_right (ρ.W (-c) (-d) (ρ.W (-a) (-b) u)) v
    rw [ρ.inner_W_right, ρ.inner_W_right, h1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ρ.inner_W_left, ρ.inner_W_left]
    simp
  have hstep1 :
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
          ⟪u, ρ.W p.1 p.2 (ρ.W c d (ρ.proj0 v))⟫_ℂ ∂(volume.prod volume) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
          (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
            (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) *
            ⟪u, ρ.W p.1 p.2 (ρ.W c d (ρ.W q.1 q.2 v))⟫_ℂ
          ∂(volume.prod volume) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => ?_)
    dsimp only
    rw [hinner_W a b, ← mul_assoc, mul_comm _ (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    ring
  rw [hstep1]
  have hshift_q : ∀ a b : ℝ,
      ∫ q : ℝ × ℝ,
          (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) *
            ⟪u, ρ.W a b (ρ.W c d (ρ.W q.1 q.2 v))⟫_ℂ ∂(volume.prod volume) =
      ∫ r : ℝ × ℝ,
          Complex.exp (-((a ^ 2 + (r.1 - c - a) ^ 2 + b ^ 2 + (r.2 - d - b) ^ 2 : ℝ) : ℂ) / 4 +
            I * (((b * (r.1 + c) - a * (r.2 + d) + (d * r.1 - c * r.2) : ℝ) : ℂ) / 2)) *
            ⟪u, ρ.W r.1 r.2 v⟫_ℂ ∂(volume.prod volume) := by
    intro a b
    have hmp : MeasurePreserving (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b)))
        (volume.prod volume) (volume.prod volume) :=
      (measurePreserving_sub_right volume (c + a)).prod (measurePreserving_sub_right volume (d + b))
    have hme : MeasurableEmbedding (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b))) :=
      ((Homeomorph.subRight (c + a)).prodCongr (Homeomorph.subRight (d + b))).measurableEmbedding
    rw [← hmp.integral_comp hme]
    refine integral_congr_ae (Eventually.of_forall fun ⟨s, t⟩ => ?_)
    dsimp only
    have hW3 : ρ.W a b (ρ.W c d (ρ.W (s - (c + a)) (t - (d + b)) v)) =
        Complex.exp (I * (((b * (s + c) - a * (t + d) + (d * s - c * t) : ℝ) : ℂ) / 2)) •
          ρ.W s t v := by
      rw [ρ.W_mul c d, map_smul, ρ.W_mul, smul_smul, ← Complex.exp_add]
      have hs : a + (c + (s - (c + a))) = s := by ring
      have ht : b + (d + (t - (d + b))) = t := by ring
      rw [hs, ht]
      congr 2
      push_cast
      ring
    rw [hW3, inner_smul_right, ← mul_assoc, Complex.ofReal_exp, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFub :
      Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-((z.1.1 ^ 2 + (z.2.1 - c - z.1.1) ^ 2 +
              z.1.2 ^ 2 + (z.2.2 - d - z.1.2) ^ 2 : ℝ) : ℂ) / 4 +
            I * (((z.1.2 * (z.2.1 + c) - z.1.1 * (z.2.2 + d) +
              (d * z.2.1 - c * z.2.2) : ℝ) : ℂ) / 2)) *
            ⟪u, ρ.W z.2.1 z.2.2 v⟫_ℂ)
        ((volume.prod volume).prod (volume.prod volume)) := by
    have hcont : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-((z.1.1 ^ 2 + (z.2.1 - c - z.1.1) ^ 2 +
              z.1.2 ^ 2 + (z.2.2 - d - z.1.2) ^ 2 : ℝ) : ℂ) / 4 +
            I * (((z.1.2 * (z.2.1 + c) - z.1.1 * (z.2.2 + d) +
              (d * z.2.1 - c * z.2.2) : ℝ) : ℂ) / 2)) *
            ⟪u, ρ.W z.2.1 z.2.2 v⟫_ℂ) := by
      have h1 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (-((z.1.1 ^ 2 + (z.2.1 - c - z.1.1) ^ 2 +
              z.1.2 ^ 2 + (z.2.2 - d - z.1.2) ^ 2 : ℝ) : ℂ) / 4 +
            I * (((z.1.2 * (z.2.1 + c) - z.1.1 * (z.2.2 + d) +
              (d * z.2.1 - c * z.2.2) : ℝ) : ℂ) / 2))) := by fun_prop
      have h2 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ⟪u, ρ.W z.2.1 z.2.2 v⟫_ℂ) :=
        continuous_const.inner ((ρ.continuous_W v).comp continuous_snd)
      exact h1.mul h2
    have hbound : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.exp (-(z.1.1 ^ 2 + z.1.2 ^ 2) / 4) *
          Real.exp (-((z.2.1 - c - z.1.1) ^ 2 + (z.2.2 - d - z.1.2) ^ 2) / 4) *
          (‖u‖ * ‖v‖)) ((volume.prod volume).prod (volume.prod volume)) := by
      have hmeas : AEStronglyMeasurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.exp (-(z.1.1 ^ 2 + z.1.2 ^ 2) / 4) *
            Real.exp (-((z.2.1 - c - z.1.1) ^ 2 + (z.2.2 - d - z.1.2) ^ 2) / 4))
          ((volume.prod volume).prod (volume.prod volume)) :=
        (by fun_prop : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.exp (-(z.1.1 ^ 2 + z.1.2 ^ 2) / 4) *
            Real.exp (-((z.2.1 - c - z.1.1) ^ 2 + (z.2.2 - d - z.1.2) ^ 2) / 4)
        ).aestronglyMeasurable
      have hint_inner : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.exp (-(z.1.1 ^ 2 + z.1.2 ^ 2) / 4) *
            Real.exp (-((z.2.1 - c - z.1.1) ^ 2 + (z.2.2 - d - z.1.2) ^ 2) / 4))
          ((volume.prod volume).prod (volume.prod volume)) := by
        rw [integrable_prod_iff hmeas]
        refine ⟨Eventually.of_forall fun ⟨a, b⟩ => ?_, ?_⟩
        · have hmp : MeasurePreserving (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b)))
              (volume.prod volume) (volume.prod volume) :=
            (measurePreserving_sub_right volume (c + a)).prod
              (measurePreserving_sub_right volume (d + b))
          have hme : MeasurableEmbedding (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b))) :=
            ((Homeomorph.subRight (c + a)).prodCongr
              (Homeomorph.subRight (d + b))).measurableEmbedding
          have hi := ((hmp.integrable_comp_emb hme).mpr integrable_gaussian_2d).const_mul
            (Real.exp (-(a ^ 2 + b ^ 2) / 4))
          exact hi.congr (Eventually.of_forall fun ⟨s, t⟩ => by
            simp only [Function.comp_apply]; congr 3; ring)
        · have heq : (fun p : ℝ × ℝ => ∫ r : ℝ × ℝ,
              ‖Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) *
                Real.exp (-((r.1 - c - p.1) ^ 2 + (r.2 - d - p.2) ^ 2) / 4)‖
                ∂(volume.prod volume)) =
              fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) *
                ∫ q : ℝ × ℝ, Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) ∂(volume.prod volume) := by
            funext ⟨a, b⟩
            have hmp : MeasurePreserving (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b)))
                (volume.prod volume) (volume.prod volume) :=
              (measurePreserving_sub_right volume (c + a)).prod
                (measurePreserving_sub_right volume (d + b))
            have hme : MeasurableEmbedding (fun r : ℝ × ℝ => (r.1 - (c + a), r.2 - (d + b))) :=
              ((Homeomorph.subRight (c + a)).prodCongr
                (Homeomorph.subRight (d + b))).measurableEmbedding
            rw [← integral_const_mul]
            conv_rhs => rw [← hmp.integral_comp hme]
            refine integral_congr_ae (Eventually.of_forall fun ⟨s, t⟩ => ?_)
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
            congr 3; ring
          rw [heq]
          exact integrable_gaussian_2d.mul_const _
      exact hint_inner.mul_const (‖u‖ * ‖v‖)
    refine hbound.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨⟨a, b⟩, ⟨s, t⟩⟩ => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((a ^ 2 + (s - c - a) ^ 2 + b ^ 2 + (t - d - b) ^ 2 : ℝ) : ℂ) / 4 +
        I * (((b * (s + c) - a * (t + d) + (d * s - c * t) : ℝ) : ℂ) / 2)).re =
        -(a ^ 2 + b ^ 2) / 4 + -((s - c - a) ^ 2 + (t - d - b) ^ 2) / 4 := by
      simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im]
      ring
    rw [hre, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    calc ‖⟪u, ρ.W s t v⟫_ℂ‖ ≤ ‖u‖ * ‖ρ.W s t v‖ := norm_inner_le_norm _ _
      _ = ‖u‖ * ‖v‖ := by rw [(ρ.W s t).norm_map]
  have hswap :
      ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
          (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
            (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) *
            ⟪u, ρ.W p.1 p.2 (ρ.W c d (ρ.W q.1 q.2 v))⟫_ℂ
          ∂(volume.prod volume) ∂(volume.prod volume) =
      ∫ r : ℝ × ℝ,
          ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) *
            (Real.exp (-(r.1 ^ 2 + r.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ
          ∂(volume.prod volume) := by
    have h1 :
        ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
            (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
              (Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 4) : ℂ) *
              ⟪u, ρ.W p.1 p.2 (ρ.W c d (ρ.W q.1 q.2 v))⟫_ℂ
            ∂(volume.prod volume) ∂(volume.prod volume) =
        ∫ p : ℝ × ℝ, ∫ r : ℝ × ℝ,
            Complex.exp (-((p.1 ^ 2 + (r.1 - c - p.1) ^ 2 +
                p.2 ^ 2 + (r.2 - d - p.2) ^ 2 : ℝ) : ℂ) / 4 +
              I * (((p.2 * (r.1 + c) - p.1 * (r.2 + d) + (d * r.1 - c * r.2) : ℝ) : ℂ) / 2)) *
              ⟪u, ρ.W r.1 r.2 v⟫_ℂ
            ∂(volume.prod volume) ∂(volume.prod volume) :=
      integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ => hshift_q a b)
    rw [h1, ← integral_prod _ hFub, integral_prod_symm _ hFub]
    refine integral_congr_ae (Eventually.of_forall fun ⟨s, t⟩ => ?_)
    dsimp only
    have hsep :
        (fun p : ℝ × ℝ =>
          Complex.exp (-((p.1 ^ 2 + (s - c - p.1) ^ 2 +
              p.2 ^ 2 + (t - d - p.2) ^ 2 : ℝ) : ℂ) / 4 +
            I * (((p.2 * (s + c) - p.1 * (t + d) + (d * s - c * t) : ℝ) : ℂ) / 2)) *
            ⟪u, ρ.W s t v⟫_ℂ) =
        fun p : ℝ × ℝ =>
          (Complex.exp (-(p.1 ^ 2 + ((s - c) - p.1) ^ 2 : ℝ) / 4 +
              I * (p.1 : ℂ) * ((-(t + d) : ℝ) : ℂ) / 2) *
            Complex.exp (-(p.2 ^ 2 + ((t - d) - p.2) ^ 2 : ℝ) / 4 +
              I * (p.2 : ℂ) * ((s + c : ℝ) : ℂ) / 2)) *
            (Complex.exp (I * (((d * s - c * t : ℝ) : ℂ) / 2)) * ⟪u, ρ.W s t v⟫_ℂ) := by
      funext ⟨a, b⟩
      rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hprod_c :
        ∫ p : ℝ × ℝ,
          Complex.exp (-(p.1 ^ 2 + ((s - c) - p.1) ^ 2 : ℝ) / 4 +
              I * (p.1 : ℂ) * ((-(t + d) : ℝ) : ℂ) / 2) *
            Complex.exp (-(p.2 ^ 2 + ((t - d) - p.2) ^ 2 : ℝ) / 4 +
              I * (p.2 : ℂ) * ((s + c : ℝ) : ℂ) / 2) ∂(volume.prod volume) =
        (∫ a : ℝ, Complex.exp (-(a ^ 2 + ((s - c) - a) ^ 2 : ℝ) / 4 +
              I * (a : ℂ) * ((-(t + d) : ℝ) : ℂ) / 2) ∂volume) *
          (∫ b : ℝ, Complex.exp (-(b ^ 2 + ((t - d) - b) ^ 2 : ℝ) / 4 +
              I * (b : ℂ) * ((s + c : ℝ) : ℂ) / 2) ∂volume) :=
      MeasureTheory.integral_prod_mul
        (fun a : ℝ => Complex.exp (-(a ^ 2 + ((s - c) - a) ^ 2 : ℝ) / 4 +
          I * (a : ℂ) * ((-(t + d) : ℝ) : ℂ) / 2))
        (fun b : ℝ => Complex.exp (-(b ^ 2 + ((t - d) - b) ^ 2 : ℝ) / 4 +
          I * (b : ℂ) * ((s + c : ℝ) : ℂ) / 2))
    rw [hsep, integral_mul_const, hprod_c,
      gaussian_convolution_1d (s - c) (-(t + d)),
      gaussian_convolution_1d (t - d) (s + c)]
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    calc _ = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
          (Complex.exp (-(((s - c) ^ 2 + (-(t + d)) ^ 2 : ℝ) : ℂ) / 8 +
              I * ((s - c : ℝ) : ℂ) * ((-(t + d) : ℝ) : ℂ) / 4) *
            Complex.exp (-(((t - d) ^ 2 + (s + c) ^ 2 : ℝ) : ℂ) / 8 +
              I * ((t - d : ℝ) : ℂ) * ((s + c : ℝ) : ℂ) / 4) *
            Complex.exp (I * (((d * s - c * t : ℝ) : ℂ) / 2))) * ⟪u, ρ.W s t v⟫_ℂ := by ring
      _ = ((2 * Real.pi : ℝ) : ℂ) *
            (Complex.exp (-(c ^ 2 + d ^ 2 : ℝ) / 4) * Complex.exp (-(s ^ 2 + t ^ 2 : ℝ) / 4)) *
            ⟪u, ρ.W s t v⟫_ℂ := by
          rw [hsq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 3
          push_cast
          ring
      _ = ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) *
            (Real.exp (-(s ^ 2 + t ^ 2) / 4) : ℂ) * ⟪u, ρ.W s t v⟫_ℂ := by
          simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
            Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
          ring
  rw [hswap]
  have hconst :
      ∫ r : ℝ × ℝ, ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ) *
          (Real.exp (-(r.1 ^ 2 + r.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ
        ∂(volume.prod volume) =
      (((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-(c ^ 2 + d ^ 2) / 4) : ℂ)) *
        ∫ r : ℝ × ℝ, (Real.exp (-(r.1 ^ 2 + r.2 ^ 2) / 4) : ℂ) * ⟪u, ρ.W r.1 r.2 v⟫_ℂ
          ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    ring
  rw [hconst]
  have hpi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hpi0]

/-- `proj0` is idempotent: $P_0^2 = P_0$. -/
theorem proj0_idem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) (v : H) : ρ.proj0 (ρ.proj0 v) = ρ.proj0 v := by
  have h := ρ.proj0_W_proj0 0 0 v
  simp only [ρ.W_zero_zero, zero_pow two_ne_zero, add_zero, neg_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, one_smul] at h
  exact h

/-- **Non-vanishing of the von Neumann projection:** if $H$ is nontrivial, then there exists
$v \in H$ with $P_0 v \ne 0$. Proved by iterated 1D Fourier inversion on
$f_{u,v}(a, b) = e^{-(a^2+b^2)/4} \langle u, W(a, b) v \rangle$. -/
theorem exists_proj0_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : WeylRep H) [Nontrivial H] : ∃ v : H, ρ.proj0 v ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hconj_zero : ∀ x y : ℝ,
      ∫ a : ℝ, ∫ b : ℝ,
          Complex.exp (I * ((a * y - b * x : ℝ) : ℂ)) *
            (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪v, ρ.W a b v⟫_ℂ ∂volume ∂volume = 0 := by
    intro x y
    have h0 : ⟪v, ρ.W x y (ρ.proj0 (ρ.W (-x) (-y) v))⟫_ℂ = 0 := by
      rw [h, map_zero, inner_zero_right]
    rw [ρ.inner_W_right, ρ.inner_proj0_right] at h0
    have hpi0 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have hint0 := (mul_eq_zero.mp h0).resolve_left hpi0
    have hint_f : Integrable (fun p : ℝ × ℝ =>
        (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
          ⟪ρ.W (-x) (-y) v, ρ.W p.1 p.2 (ρ.W (-x) (-y) v)⟫_ℂ) (volume.prod volume) := by
      have hi := (innerSL ℂ (ρ.W (-x) (-y) v)).integrable_comp
        (ρ.integrable_W_gaussian (ρ.W (-x) (-y) v))
      simpa [inner_smul_right] using hi
    rw [integral_prod _ hint_f] at hint0
    rw [← hint0]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    rw [ρ.inner_W_left, neg_neg, neg_neg, ρ.W_conj, inner_smul_right]
    ring
  have hgx_zero : ∀ x : ℝ, ∀ a : ℝ,
      ∫ b : ℝ, Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
        (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪v, ρ.W a b v⟫_ℂ ∂volume = 0 := by
    intro x
    let g : ℝ → ℂ := fun a =>
      ∫ b : ℝ, Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
        (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪v, ρ.W a b v⟫_ℂ ∂volume
    have hg_cont : Continuous g := by
      refine continuous_of_dominated
        (bound := fun b : ℝ => Real.exp (-b ^ 2 / 4) * (‖v‖ * ‖v‖)) ?_ ?_ ?_ ?_
      · intro a
        have hc1 : Continuous (fun b : ℝ =>
            Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
              (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ)) := by fun_prop
        have hc : Continuous (fun b : ℝ =>
            Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
              (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪v, ρ.W a b v⟫_ℂ) :=
          hc1.mul (continuous_const.inner
            ((ρ.continuous_W v).comp (continuous_const.prodMk continuous_id)))
        exact hc.aestronglyMeasurable
      · intro a
        refine Eventually.of_forall fun b => ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖Complex.exp (-I * ((b * x : ℝ) : ℂ))‖ = 1 := by
          have : -I * ((b * x : ℝ) : ℂ) = (((-(b * x) : ℝ) : ℂ) * I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(a ^ 2 + b ^ 2) / 4) ≤ Real.exp (-b ^ 2 / 4) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg a]
        have hinner : ‖⟪v, ρ.W a b v⟫_ℂ‖ ≤ ‖v‖ * ‖v‖ := by
          calc ‖⟪v, ρ.W a b v⟫_ℂ‖ ≤ ‖v‖ * ‖ρ.W a b v‖ := norm_inner_le_norm _ _
            _ = ‖v‖ * ‖v‖ := by rw [(ρ.W a b).norm_map]
        exact mul_le_mul hexp hinner (norm_nonneg _) (Real.exp_pos _).le
      · have h1 : Integrable (fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        refine (h1.mul_const (‖v‖ * ‖v‖)).congr (Eventually.of_forall fun b => ?_)
        dsimp only
        congr 2; ring
      · refine Eventually.of_forall fun b => ?_
        have hc1 : Continuous (fun a : ℝ =>
            Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
              (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ)) := by fun_prop
        exact hc1.mul (continuous_const.inner
          ((ρ.continuous_W v).comp (continuous_id.prodMk continuous_const)))
    have hg_int : Integrable g volume := by
      have h1 : Integrable (fun a : ℝ => Real.exp (-(1 / 4 : ℝ) * a ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      have hb : Integrable (fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      refine (h1.mul_const ((∫ b : ℝ, Real.exp (-(1 / 4 : ℝ) * b ^ 2) ∂volume) * (‖v‖ * ‖v‖))).mono'
        hg_cont.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
      calc ‖g a‖ ≤ ∫ b : ℝ, ‖Complex.exp (-I * ((b * x : ℝ) : ℂ)) *
              (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) * ⟪v, ρ.W a b v⟫_ℂ‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ b : ℝ, Real.exp (-(1 / 4 : ℝ) * a ^ 2) *
              (Real.exp (-(1 / 4 : ℝ) * b ^ 2) * (‖v‖ * ‖v‖)) ∂volume := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((hb.mul_const _).const_mul _) (Eventually.of_forall fun b => ?_)
            dsimp only
            rw [norm_mul, norm_mul]
            have h1' : ‖Complex.exp (-I * ((b * x : ℝ) : ℂ))‖ = 1 := by
              have : -I * ((b * x : ℝ) : ℂ) = (((-(b * x) : ℝ) : ℂ) * I) := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [h1', one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (-(a ^ 2 + b ^ 2) / 4) =
                Real.exp (-(1 / 4 : ℝ) * a ^ 2) * Real.exp (-(1 / 4 : ℝ) * b ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp, mul_assoc]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
            calc ‖⟪v, ρ.W a b v⟫_ℂ‖ ≤ ‖v‖ * ‖ρ.W a b v‖ := norm_inner_le_norm _ _
              _ = ‖v‖ * ‖v‖ := by rw [(ρ.W a b).norm_map]
        _ = Real.exp (-(1 / 4 : ℝ) * a ^ 2) *
              ((∫ b : ℝ, Real.exp (-(1 / 4 : ℝ) * b ^ 2) ∂volume) * (‖v‖ * ‖v‖)) := by
            rw [integral_const_mul, integral_mul_const]
    have hFg : 𝓕 g = 0 := by
      funext ξ
      simp only [Pi.zero_apply]
      rw [Real.fourier_eq']
      have h0 := hconj_zero x (-2 * Real.pi * ξ)
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      simp only [smul_eq_mul, g, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      dsimp only
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    have hinv := hg_cont.fourierInv_fourier_eq hg_int (by rw [hFg]; exact integrable_zero _ _ _)
    rw [hFg] at hinv
    intro a
    have hval := congrFun hinv a
    simp only [Real.fourierInv_eq, Pi.zero_apply, smul_zero, integral_zero] at hval
    exact hval.symm
  let h0f : ℝ → ℂ := fun b => (Real.exp (-b ^ 2 / 4) : ℂ) * ⟪v, ρ.W 0 b v⟫_ℂ
  have hh0_cont : Continuous h0f := by
    have hc1 : Continuous (fun b : ℝ => (Real.exp (-b ^ 2 / 4) : ℂ)) := by fun_prop
    exact hc1.mul (continuous_const.inner
      ((ρ.continuous_W v).comp (continuous_const.prodMk continuous_id)))
  have hh0_int : Integrable h0f volume := by
    have h1 : Integrable (fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine (h1.mul_const (‖v‖ * ‖v‖)).mono' hh0_cont.aestronglyMeasurable
      (Eventually.of_forall fun b => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-b ^ 2 / 4) = Real.exp (-(1 / 4 : ℝ) * b ^ 2) := by congr 1; ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ‖⟪v, ρ.W 0 b v⟫_ℂ‖ ≤ ‖v‖ * ‖ρ.W 0 b v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖v‖ := by rw [(ρ.W 0 b).norm_map]
  have hFh0 : 𝓕 h0f = 0 := by
    funext ξ
    simp only [Pi.zero_apply]
    rw [Real.fourier_eq']
    have hz := hgx_zero (2 * Real.pi * ξ) 0
    rw [← hz]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    simp only [smul_eq_mul, h0f, RCLike.inner_apply, conj_trivial, zero_pow two_ne_zero, zero_add]
    rw [← mul_assoc]
    congr 2
    push_cast
    ring
  have hinv0 := hh0_cont.fourierInv_fourier_eq hh0_int (by rw [hFh0]; exact integrable_zero _ _ _)
  rw [hFh0] at hinv0
  have h00 := congrFun hinv0 0
  simp only [Real.fourierInv_eq, Pi.zero_apply, smul_zero, integral_zero, h0f,
    zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul,
    ρ.W_zero_zero] at h00
  exact hv (inner_self_eq_zero.mp h00.symm)

end WeylRep

/-!

## C. The Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$

-/

/-- The one-dimensional wave-mechanics Hilbert space $L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable abbrev WaveL2 := Lp (α := ℝ) ℂ 2 (volume : Measure ℝ)

lemma memLp_phaseMul (a : ℝ) (ψ : WaveL2) :
    MemLp (fun x : ℝ => Complex.exp (I * (a : ℂ) * (x : ℂ)) * ψ x) 2 volume := by
  refine (Lp.memLp ψ).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (by fun_prop : Continuous fun x : ℝ =>
      Complex.exp (I * (a : ℂ) * (x : ℂ))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
  · rw [norm_mul]
    have h1 : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
      have : I * (a : ℂ) * (x : ℂ) = (((a * x : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

/-- The Schrödinger position-exponent unitary $(U_S(a)\psi)(x) = e^{iax}\psi(x)$ on
$L^2(\mathbb{R})$. -/
noncomputable def schrodingerU (a : ℝ) : WaveL2 ≃ₗᵢ[ℂ] WaveL2 where
  toFun ψ := (memLp_phaseMul a ψ).toLp _
  invFun ψ := (memLp_phaseMul (-a) ψ).toLp _
  map_add' φ ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a (φ + ψ)).coeFn_toLp,
      Lp.coeFn_add ((memLp_phaseMul a φ).toLp _) ((memLp_phaseMul a ψ).toLp _),
      (memLp_phaseMul a φ).coeFn_toLp, (memLp_phaseMul a ψ).coeFn_toLp,
      Lp.coeFn_add φ ψ] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_phaseMul a ψ).toLp _),
      (memLp_phaseMul a ψ).coeFn_toLp, Lp.coeFn_smul c ψ] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  left_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul (-a) ((memLp_phaseMul a ψ).toLp _)).coeFn_toLp,
      (memLp_phaseMul a ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    have h0 : I * ((-a : ℝ) : ℂ) * (x : ℂ) + I * (a : ℂ) * (x : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_phaseMul a ((memLp_phaseMul (-a) ψ).toLp _)).coeFn_toLp,
      (memLp_phaseMul (-a) ψ).coeFn_toLp] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add]
    have h0 : I * (a : ℂ) * (x : ℂ) + I * ((-a : ℝ) : ℂ) * (x : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' ψ := by
    change ‖(memLp_phaseMul a ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_phaseMul a ψ).coeFn_toLp]
    refine eLpNorm_congr_norm_ae (memLp_phaseMul a ψ).aestronglyMeasurable
      (Lp.aestronglyMeasurable ψ) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
      have : I * (a : ℂ) * (x : ℂ) = (((a * x : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]

lemma schrodingerU_ae (a : ℝ) (ψ : WaveL2) :
    (schrodingerU a ψ : ℝ → ℂ) =ᵐ[volume] fun x => Complex.exp (I * (a : ℂ) * (x : ℂ)) * ψ x :=
  (memLp_phaseMul a ψ).coeFn_toLp

/-- The Schrödinger translation unitary $(V_S(b)\psi)(x) = \psi(x + b)$ on $L^2(\mathbb{R})$. -/
noncomputable def schrodingerV (b : ℝ) : WaveL2 ≃ₗᵢ[ℂ] WaveL2 where
  toFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)
  invFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + (-b))
    (measurePreserving_add_right volume (-b))
  map_add' φ ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).map_add φ ψ
  map_smul' c ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).map_smul c ψ
  left_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume b)
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ => x + b) (measurePreserving_add_right volume b) ψ)
      (measurePreserving_add_right volume (-b))
    have h1' := (measurePreserving_add_right volume (-b)).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx2 hx1
    change (Lp.compMeasurePreserving (fun x : ℝ => x + (-b)) _
      (Lp.compMeasurePreserving (fun x : ℝ => x + b) _ ψ)) x = ψ x
    rw [hx2, hx1]
    simp
  right_inv ψ := by
    refine Lp.ext_iff.mpr ?_
    have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume (-b))
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun x : ℝ => x + (-b))
        (measurePreserving_add_right volume (-b)) ψ)
      (measurePreserving_add_right volume b)
    have h1' := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx2 hx1
    change (Lp.compMeasurePreserving (fun x : ℝ => x + b) _
      (Lp.compMeasurePreserving (fun x : ℝ => x + (-b)) _ ψ)) x = ψ x
    rw [hx2, hx1]
    simp
  norm_map' ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : ℝ => x + b)
    (measurePreserving_add_right volume b)).norm_map ψ

lemma schrodingerV_ae (b : ℝ) (ψ : WaveL2) :
    (schrodingerV b ψ : ℝ → ℂ) =ᵐ[volume] fun x => ψ (x + b) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_add_right volume b)

private lemma norm_sq_WaveL2 (ψ : WaveL2) : ‖ψ‖ ^ 2 = ∫ x : ℝ, ‖ψ x‖ ^ 2 ∂volume := by
  have h : ⟪ψ, ψ⟫_ℂ = ∫ x : ℝ, ⟪ψ x, ψ x⟫_ℂ ∂volume := L2.inner_def ψ ψ
  have h1 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h1, h]
  have hint : Integrable (fun x : ℝ => ⟪ψ x, ψ x⟫_ℂ) volume := L2.integrable_inner ψ ψ
  change Complex.reCLM (∫ x : ℝ, ⟪ψ x, ψ x⟫_ℂ ∂volume) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (⟪ψ x, ψ x⟫_ℂ).re = ‖ψ x‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma continuous_schrodingerU (ψ : WaveL2) :
    Continuous (fun a : ℝ => schrodingerU a ψ) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hdom : Integrable (fun x : ℝ => 4 * ‖ψ x‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)).const_mul 4
  have ht : Tendsto (fun a : ℝ =>
      ∫ x : ℝ, ‖(Complex.exp (I * (a : ℂ) * (x : ℂ)) -
        Complex.exp (I * (a₀ : ℂ) * (x : ℂ))) * ψ x‖ ^ 2 ∂volume)
      (𝓝 a₀) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖ψ x‖ ^ 2) ?_ ?_ hdom ?_
    · refine Eventually.of_forall fun a => ?_
      have hm : AEStronglyMeasurable (fun x : ℝ =>
          (Complex.exp (I * (a : ℂ) * (x : ℂ)) -
            Complex.exp (I * (a₀ : ℂ) * (x : ℂ))) * ψ x) volume :=
        ((by fun_prop : Continuous fun x : ℝ =>
            Complex.exp (I * (a : ℂ) * (x : ℂ)) -
              Complex.exp (I * (a₀ : ℂ) * (x : ℂ))).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)
      exact (hm.norm.pow 2)
    · refine Eventually.of_forall fun a => Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have htri : ‖Complex.exp (I * (a : ℂ) * (x : ℂ)) -
          Complex.exp (I * (a₀ : ℂ) * (x : ℂ))‖ ≤ 2 := by
        have h1 : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
          have : I * (a : ℂ) * (x : ℂ) = (((a * x : ℝ) : ℂ) * I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖Complex.exp (I * (a₀ : ℂ) * (x : ℂ))‖ = 1 := by
          have : I * (a₀ : ℂ) * (x : ℂ) = (((a₀ * x : ℝ) : ℂ) * I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        calc _ ≤ ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ +
              ‖Complex.exp (I * (a₀ : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [h1, h2]; norm_num
      have hsq : ‖Complex.exp (I * (a : ℂ) * (x : ℂ)) -
          Complex.exp (I * (a₀ : ℂ) * (x : ℂ))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp (I * (a : ℂ) * (x : ℂ)) -
          Complex.exp (I * (a₀ : ℂ) * (x : ℂ)))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have hc : Continuous (fun a : ℝ =>
          ‖(Complex.exp (I * (a : ℂ) * (x : ℂ)) -
            Complex.exp (I * (a₀ : ℂ) * (x : ℂ))) * ψ x‖ ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := a₀)).tendsto
  simp only [integral_zero] at ht
  have hball := Metric.tendsto_nhds.mp ht (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [hball] with a ha
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at ha
  have hnorm_sq : ‖schrodingerU a ψ - schrodingerU a₀ ψ‖ ^ 2 =
      ∫ x : ℝ, ‖(Complex.exp (I * (a : ℂ) * (x : ℂ)) -
        Complex.exp (I * (a₀ : ℂ) * (x : ℂ))) * ψ x‖ ^ 2 ∂volume := by
    rw [norm_sq_WaveL2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (schrodingerU a ψ) (schrodingerU a₀ ψ),
      schrodingerU_ae a ψ, schrodingerU_ae a₀ ψ] with x hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, ← sub_mul]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (schrodingerU a ψ - schrodingerU a₀ ψ)]

private lemma continuous_schrodingerV_schwartz (η : 𝓢(ℝ, ℂ)) :
    Continuous (fun b : ℝ => schrodingerV b (η.toLp 2 volume)) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨C, hC⟩ := η.decay' 2 0
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [norm_zero, zero_pow two_ne_zero, zero_mul] at this
    exact le_trans (by norm_num) this
  obtain ⟨C0, hC0'⟩ := η.decay' 0 0
  let M : ℝ := max C C0
  have hM0 : 0 ≤ M := le_trans hC0 (le_max_left _ _)
  have hη_bound : ∀ y : ℝ, ‖η y‖ ≤ (2 * M) / (1 + y ^ 2) := by
    intro y
    have h0 : ‖η y‖ ≤ C0 := by
      change ‖η.toFun y‖ ≤ C0
      simpa using hC0' y
    have h2 : |y| ^ 2 * ‖η y‖ ≤ C := by
      change |y| ^ 2 * ‖η.toFun y‖ ≤ C
      simpa [Real.norm_eq_abs] using hC y
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    have hy2 : ‖η y‖ * y ^ 2 ≤ M := by
      calc ‖η y‖ * y ^ 2 = |y| ^ 2 * ‖η y‖ := by rw [sq_abs, mul_comm]
        _ ≤ C := h2
        _ ≤ M := le_max_left _ _
    have hy0 : ‖η y‖ ≤ M := h0.trans (le_max_right _ _)
    nlinarith
  let R : ℝ := |b₀| + 1
  have hbound_int : Integrable (fun x : ℝ =>
      4 * ((2 * M) / (1 + (max (|x| - R) 0) ^ 2)) ^ 2) volume := by
    have hbase : Integrable (fun x : ℝ => (1 + (max (|x| - R) 0) ^ 2)⁻¹ ^ 2) volume := by
      have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have hle : ∀ x : ℝ, (1 + (max (|x| - R) 0) ^ 2)⁻¹ ^ 2 ≤
          ((1 + R ^ 2) * 2) * (1 + x ^ 2)⁻¹ := by
        intro x
        have hpos1 : 0 < 1 + (max (|x| - R) 0) ^ 2 := by positivity
        have hpos2 : 0 < 1 + x ^ 2 := by positivity
        have hsq_le : (1 + (max (|x| - R) 0) ^ 2)⁻¹ ^ 2 ≤ (1 + (max (|x| - R) 0) ^ 2)⁻¹ := by
          have : (1 + (max (|x| - R) 0) ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [sq_nonneg (max (|x| - R) 0)])
          nlinarith [inv_nonneg.mpr hpos1.le]
        refine hsq_le.trans ?_
        rw [inv_le_iff_one_le_mul₀ hpos1]
        have hmul : ((1 + R ^ 2) * 2) * (1 + x ^ 2)⁻¹ * (1 + (max (|x| - R) 0) ^ 2) =
            ((1 + R ^ 2) * 2 * (1 + (max (|x| - R) 0) ^ 2)) / (1 + x ^ 2) := by ring
        rw [hmul, one_le_div hpos2]
        by_cases hx : |x| ≤ R
        · have hx2 : x ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs x]
            nlinarith [abs_nonneg x]
          nlinarith [sq_nonneg (max (|x| - R) 0)]
        · push Not at hx
          have hm : max (|x| - R) 0 = |x| - R := max_eq_left (by linarith)
          rw [hm]
          have htri : x ^ 2 ≤ 2 * ((|x| - R) ^ 2 + R ^ 2) := by
            have : |x| = (|x| - R) + R := by ring
            have hsq : x ^ 2 = ((|x| - R) + R) ^ 2 := by rw [← sq_abs, ← this]
            nlinarith [sq_nonneg ((|x| - R) - R)]
          nlinarith [sq_nonneg R, sq_nonneg (|x| - R)]
      refine (h1.const_mul ((1 + R ^ 2) * 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (fun x : ℝ => (1 + (max (|x| - R) 0) ^ 2)⁻¹ ^ 2) :=
          ((Continuous.inv₀ (by fun_prop) fun x => by positivity).pow 2)
        exact hcont.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle x
    refine (hbase.const_mul (4 * (2 * M) ^ 2)).congr (Eventually.of_forall fun x => ?_)
    ring
  have ht : Tendsto (fun b : ℝ => ∫ x : ℝ, ‖η (x + b) - η (x + b₀)‖ ^ 2 ∂volume)
      (𝓝 b₀) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 4 * ((2 * M) / (1 + (max (|x| - R) 0) ^ 2)) ^ 2) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun b => ?_
      exact (by fun_prop : Continuous fun x : ℝ =>
        ‖η (x + b) - η (x + b₀)‖ ^ 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds b₀ zero_lt_one] with b hb
      refine Eventually.of_forall fun x => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hb
      have hb_abs : |b| ≤ R := by
        have := abs_sub_abs_le_abs_sub b b₀
        linarith
      have hb0_abs : |b₀| ≤ R := by linarith
      have hshift : ∀ t : ℝ, |t| ≤ R → ‖η (x + t)‖ ≤ (2 * M) / (1 + (max (|x| - R) 0) ^ 2) := by
        intro t ht'
        refine (hη_bound (x + t)).trans ?_
        have hmax : max (|x| - R) 0 ≤ |x + t| := by
          apply max_le _ (abs_nonneg _)
          have := abs_sub_abs_le_abs_sub x (-t)
          simp only [sub_neg_eq_add, abs_neg] at this
          linarith
        have hsq : max (|x| - R) 0 ^ 2 ≤ (x + t) ^ 2 := by
          rw [← sq_abs (x + t)]
          nlinarith [hmax, le_max_right (|x| - R) 0, abs_nonneg (x + t)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have htri : ‖η (x + b) - η (x + b₀)‖ ≤ 2 * ((2 * M) / (1 + (max (|x| - R) 0) ^ 2)) := by
        calc ‖η (x + b) - η (x + b₀)‖
            ≤ ‖η (x + b)‖ + ‖η (x + b₀)‖ := norm_sub_le _ _
          _ ≤ (2 * M) / (1 + (max (|x| - R) 0) ^ 2) +
                (2 * M) / (1 + (max (|x| - R) 0) ^ 2) :=
              add_le_add (hshift b hb_abs) (hshift b₀ hb0_abs)
          _ = 2 * ((2 * M) / (1 + (max (|x| - R) 0) ^ 2)) := by ring
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (η (x + b) - η (x + b₀)),
        div_nonneg (by positivity : 0 ≤ 2 * M) (by positivity : 0 ≤ 1 + (max (|x| - R) 0) ^ 2)]
    · refine Eventually.of_forall fun x => ?_
      have hc : Continuous (fun b : ℝ => ‖η (x + b) - η (x + b₀)‖ ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := b₀)).tendsto
  simp only [integral_zero] at ht
  have hball := Metric.tendsto_nhds.mp ht (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [hball] with b hb
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hb
  have hnorm_sq : ‖schrodingerV b (η.toLp 2 volume) - schrodingerV b₀ (η.toLp 2 volume)‖ ^ 2 =
      ∫ x : ℝ, ‖η (x + b) - η (x + b₀)‖ ^ 2 ∂volume := by
    rw [norm_sq_WaveL2]
    refine integral_congr_ae ?_
    have h1 := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp η 2 volume)
    have h2 := (measurePreserving_add_right volume b₀).quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp η 2 volume)
    filter_upwards [Lp.coeFn_sub (schrodingerV b (η.toLp 2 volume))
        (schrodingerV b₀ (η.toLp 2 volume)),
      schrodingerV_ae b (η.toLp 2 volume), schrodingerV_ae b₀ (η.toLp 2 volume), h1, h2]
      with x hs hv1 hv2 hη1 hη2
    simp only [Function.comp_apply] at hη1 hη2
    rw [hs, Pi.sub_apply, hv1, hv2, hη1, hη2]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (schrodingerV b (η.toLp 2 volume) - schrodingerV b₀ (η.toLp 2 volume))]

lemma continuous_schrodingerV (ψ : WaveL2) :
    Continuous (fun b : ℝ => schrodingerV b ψ) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdense : Dense (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ))) :=
    SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure ℝ)) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨_, ⟨η, rfl⟩, hη⟩ := Metric.mem_closure_iff.mp (hdense ψ) (ε / 3) (by positivity)
  have hcont := Metric.continuousAt_iff.mp
    ((continuous_schrodingerV_schwartz η).continuousAt (x := b₀)) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hV⟩ := hcont
  refine ⟨δ, hδ, fun b hb => ?_⟩
  calc dist (schrodingerV b ψ) (schrodingerV b₀ ψ)
      ≤ dist (schrodingerV b ψ) (schrodingerV b (η.toLp 2 volume)) +
          dist (schrodingerV b (η.toLp 2 volume)) (schrodingerV b₀ (η.toLp 2 volume)) +
          dist (schrodingerV b₀ (η.toLp 2 volume)) (schrodingerV b₀ ψ) := by
        linarith [dist_triangle (schrodingerV b ψ) (schrodingerV b (η.toLp 2 volume))
            (schrodingerV b₀ ψ),
          dist_triangle (schrodingerV b (η.toLp 2 volume)) (schrodingerV b₀ (η.toLp 2 volume))
            (schrodingerV b₀ ψ)]
    _ = dist ψ (η.toLp 2 volume) +
          dist (schrodingerV b (η.toLp 2 volume)) (schrodingerV b₀ (η.toLp 2 volume)) +
          dist (η.toLp 2 volume) ψ := by
        rw [(schrodingerV b).dist_map, (schrodingerV b₀).dist_map]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (η.toLp 2 volume) ψ]
        exact add_lt_add (add_lt_add hη (hV hb)) hη
    _ = ε := by ring

/-- **The Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$** (wave mechanics):
$(U_S(a)\psi)(x) = e^{iax}\psi(x)$ and $(V_S(b)\psi)(x) = \psi(x + b)$. -/
noncomputable def schrodingerWeylRep : WeylRep WaveL2 where
  U := schrodingerU
  V := schrodingerV
  U_zero ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerU_ae 0 ψ] with x hx
    simp [hx]
  U_add a b ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerU_ae (a + b) ψ, schrodingerU_ae a (schrodingerU b ψ),
      schrodingerU_ae b ψ] with x h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  V_zero ψ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [schrodingerV_ae 0 ψ] with x hx
    simp [hx]
  V_add a b ψ := by
    refine Lp.ext_iff.mpr ?_
    have h3 := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (schrodingerV_ae b ψ)
    filter_upwards [schrodingerV_ae (a + b) ψ, schrodingerV_ae a (schrodingerV b ψ), h3]
      with x h1 h2 h3'
    simp only [Function.comp_apply] at h3'
    rw [h1, h2, h3']
    simp [add_assoc]
  continuous_U := continuous_schrodingerU
  continuous_V := continuous_schrodingerV
  weyl_ccr a b ψ := by
    refine Lp.ext_iff.mpr ?_
    have h4 := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
      (schrodingerU_ae a ψ)
    filter_upwards [schrodingerU_ae a (schrodingerV b ψ), schrodingerV_ae b ψ,
      Lp.coeFn_smul (Complex.exp (-I * (a : ℂ) * (b : ℂ))) (schrodingerV b (schrodingerU a ψ)),
      schrodingerV_ae b (schrodingerU a ψ), h4] with x h1 h2 h3 h5 h6
    simp only [Function.comp_apply] at h6
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h5, h6, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The normalized ground-state Gaussian $\psi_0(x) = \pi^{-1/4} e^{-x^2/2}$ is square-integrable
on $\mathbb{R}$. -/
lemma memLp_groundGaussian :
    MemLp (fun x : ℝ => ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      (Real.exp (-x ^ 2 / 2) : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun x : ℝ =>
    ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ)).aestronglyMeasurable]
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  refine (h1.const_mul ((Real.pi ^ (-(1 / 4 : ℝ))) ^ 2)).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  ring

/-- The normalized Gaussian ground state $\psi_0 \in L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable def groundGaussian : WaveL2 :=
  memLp_groundGaussian.toLp _

lemma groundGaussian_ae :
    (groundGaussian : ℝ → ℂ) =ᵐ[volume] fun x =>
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.exp (-x ^ 2 / 2) : ℂ) :=
  memLp_groundGaussian.coeFn_toLp

/-- **Gaussian matrix element of the Schrödinger Weyl operators:**
$\langle \psi_0, W_S(a, b)\psi_0 \rangle = e^{-(a^2 + b^2)/4}$. -/
theorem inner_groundGaussian_W (a b : ℝ) :
    ⟪groundGaussian, schrodingerWeylRep.W a b groundGaussian⟫_ℂ =
      (Real.exp (-(a ^ 2 + b ^ 2) / 4) : ℂ) := by
  rw [L2.inner_def]
  have h1 := (measurePreserving_add_right volume b).quasiMeasurePreserving.ae_eq_comp
    groundGaussian_ae
  have hint :
      ∫ x : ℝ, ⟪groundGaussian x, (schrodingerWeylRep.W a b groundGaussian) x⟫_ℂ ∂volume =
      ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 +
          ((-(b : ℂ) + I * (a : ℂ))) * (x : ℂ) +
          (-(b : ℂ) ^ 2 / 2 + I * (a : ℂ) * (b : ℂ) / 2)) ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [groundGaussian_ae,
      Lp.coeFn_smul (Complex.exp (I * (a : ℂ) * (b : ℂ) / 2))
        (schrodingerU a (schrodingerV b groundGaussian)),
      schrodingerU_ae a (schrodingerV b groundGaussian),
      schrodingerV_ae b groundGaussian, h1] with x hg0 hsm hU hV hg1
    rw [RCLike.inner_apply']
    simp only [Function.comp_apply] at hg1
    have hW : schrodingerWeylRep.W a b groundGaussian =
        Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) •
          schrodingerU a (schrodingerV b groundGaussian) := rfl
    rw [hW, hsm, Pi.smul_apply, smul_eq_mul, hU, hV, hg1, hg0, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have hpi : ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) =
        ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add Real.pi_pos]
      congr 2; norm_num
    calc _ = (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
          ((Real.exp (-x ^ 2 / 2) : ℂ) * Complex.exp (I * (a : ℂ) * (b : ℂ) / 2) *
            Complex.exp (I * (a : ℂ) * (x : ℂ)) * (Real.exp (-(x + b) ^ 2 / 2) : ℂ)) := by ring
      _ = ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * _ := by
          rw [hpi]
          congr 1
          simp only [Complex.ofReal_exp]
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
  rw [hint, integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0)]
  have hpi : ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
    have h1 : (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) := by ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, hhalf, ← Complex.ofReal_cpow Real.pi_pos.le, ← Complex.ofReal_mul,
      ← Real.rpow_add Real.pi_pos]
    norm_num
  rw [← mul_assoc, hpi, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The ground Gaussian is a unit vector in $L^2(\mathbb{R})$. -/
lemma norm_groundGaussian : ‖groundGaussian‖ = 1 := by
  have h := inner_groundGaussian_W 0 0
  simp only [schrodingerWeylRep.W_zero_zero, zero_pow two_ne_zero, add_zero, neg_zero, zero_div,
    Real.exp_zero, Complex.ofReal_one, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖groundGaussian‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg groundGaussian]

/-- $L^2(\mathbb{R}, \mathbb{C})$ is nontrivial, witnessed by the unit vector `groundGaussian`. -/
lemma nontrivial_waveL2 : Nontrivial WaveL2 :=
  ⟨⟨groundGaussian, 0, fun h => by
    have h1 := norm_groundGaussian
    rw [h, norm_zero] at h1
    norm_num at h1⟩⟩

/-- **Cyclicity of the ground Gaussian in the Schrödinger representation:** the Weyl orbit
$\{W_S(a, b)\psi_0 : a, b \in \mathbb{R}\}$ spans a dense subspace of
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem dense_span_W_groundGaussian :
    (Submodule.span ℂ
      (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)).topologicalClosure =
      ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro g hg
  let f : ℝ → ℂ := fun x => (Real.exp (-x ^ 2 / 2) : ℂ) * g x
  have hf1 : Integrable f volume := by
    have hgauss : MemLp (fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop : Continuous fun x : ℝ =>
        (Real.exp (-x ^ 2 / 2) : ℂ)).aestronglyMeasurable]
      have h1 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq zero_lt_one
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      congr 1; ring
    exact hgauss.integrable_mul (Lp.memLp g)
  have hf2 : MemLp f 2 volume := by
    refine (Lp.memLp g).norm.mono'
      ((by fun_prop : Continuous fun x : ℝ => (Real.exp (-x ^ 2 / 2) : ℂ)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    calc Real.exp (-x ^ 2 / 2) * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = ‖g x‖ := one_mul _
  have hFf : 𝓕 f = 0 := by
    funext ξ
    rw [Real.fourier_eq']
    have horth : ⟪schrodingerWeylRep.W (2 * Real.pi * ξ) 0 groundGaussian, g⟫_ℂ = 0 := by
      rw [Submodule.mem_orthogonal'] at hg
      have h := hg _ (Submodule.subset_span ⟨(2 * Real.pi * ξ, 0), rfl⟩)
      rw [← inner_conj_symm, h, map_zero]
    rw [schrodingerWeylRep.W_zero_right, L2.inner_def] at horth
    have hscale :
        ∫ x : ℝ, ⟪(schrodingerU (2 * Real.pi * ξ) groundGaussian) x, g x⟫_ℂ ∂volume =
        ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          ∫ x : ℝ, Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * I) • f x ∂volume := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [schrodingerU_ae (2 * Real.pi * ξ) groundGaussian, groundGaussian_ae]
        with x hU hg0
      rw [RCLike.inner_apply', hU, hg0, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.exp_conj]
      simp only [smul_eq_mul, f, RCLike.inner_apply, conj_trivial]
      have hexp : starRingEnd ℂ (I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) =
          (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * I) := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        ring
      rw [hexp]
      ring
    change ∫ x : ℝ, ⟪(schrodingerU (2 * Real.pi * ξ) groundGaussian) x, g x⟫_ℂ ∂volume = 0 at horth
    rw [hscale] at horth
    have hpi0 : ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    exact (mul_eq_zero.mp horth).resolve_left hpi0
  have hf_zero : f =ᵐ[volume] 0 := by
    have horthS : ∀ η : 𝓢(ℝ, ℂ), ⟪η.toLp 2 volume, hf2.toLp f⟫_ℂ = 0 := by
      intro η
      let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap η
      let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
      have hφ_eq : ∀ x : ℝ, 𝓕 (φ : ℝ → ℂ) x = starRingEnd ℂ (η x) := fun x => by
        have h1 : 𝓕 φ = ψ := FourierInvPair.fourier_fourierInv_eq ψ
        have h2 := congrFun (congrArg DFunLike.coe h1) x
        simpa [ψ, SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe] using h2
      have hflip :
          ∫ ξ : ℝ, (𝓕 f ξ) • (φ ξ) ∂volume = ∫ x : ℝ, (f x) • (𝓕 (φ : ℝ → ℂ) x) ∂volume := by
        have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ ℝ)
          (f := f) (g := (φ : ℝ → ℂ))
          Real.continuous_fourierChar continuous_inner hf1 φ.integrable
        have hsymm : (innerₗ ℝ).flip = innerₗ ℝ :=
          LinearMap.ext₂ fun x y => real_inner_comm x y
        rw [hsymm] at h
        exact h
      have hzero : ∫ x : ℝ, (f x) • (𝓕 (φ : ℝ → ℂ) x) ∂volume = 0 := by
        rw [← hflip]
        simp [hFf]
      rw [L2.inner_def, ← hzero]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp η 2 volume, hf2.coeFn_toLp] with x hη hf'
      rw [hη, hf', RCLike.inner_apply', smul_eq_mul, mul_comm, hφ_eq x]
    let S : Submodule ℂ WaveL2 :=
      Submodule.span ℂ (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)))
    have hmem : hf2.toLp f ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨η, rfl⟩; exact horthS η
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have htop : S.topologicalClosure = ⊤ := by
      have hdense : Dense (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ))) :=
        SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure ℝ)) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      rw [eq_top_iff]
      intro w _
      exact closure_mono Submodule.subset_span (hdense w)
    have hbot : Sᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp htop
    rw [hbot] at hmem
    have h1 := hf2.coeFn_toLp
    rw [hmem] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hf_zero, Lp.coeFn_zero ℂ 2 volume] with x hx hz
  simp only [f, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Real.exp_ne_zero,
    false_or] at hx hz
  rw [hx, hz]

/-- The ground Gaussian is fixed by `schrodingerWeylRep.proj0`. -/
lemma proj0_groundGaussian : schrodingerWeylRep.proj0 groundGaussian = groundGaussian := by
  have hinner : ⟪groundGaussian, schrodingerWeylRep.proj0 groundGaussian⟫_ℂ = 1 := by
    rw [schrodingerWeylRep.inner_proj0_right]
    have h1 : (fun p : ℝ × ℝ => (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
        ⟪groundGaussian, schrodingerWeylRep.W p.1 p.2 groundGaussian⟫_ℂ) =
        fun p : ℝ × ℝ => ((Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2) : ℝ) : ℂ) := by
      funext ⟨a, b⟩
      rw [inner_groundGaussian_W, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have hprod :
        ∫ p : ℝ × ℝ, Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)
          ∂(volume.prod volume) =
        (∫ a : ℝ, Real.exp (-(1 / 2 : ℝ) * a ^ 2) ∂volume) *
          (∫ b : ℝ, Real.exp (-(1 / 2 : ℝ) * b ^ 2) ∂volume) :=
      MeasureTheory.integral_prod_mul
        (fun a : ℝ => Real.exp (-(1 / 2 : ℝ) * a ^ 2))
        (fun b : ℝ => Real.exp (-(1 / 2 : ℝ) * b ^ 2))
    rw [h1, integral_complex_ofReal, hprod, integral_gaussian]
    have hpi : ((Real.sqrt (Real.pi / (1 / 2 : ℝ)) * Real.sqrt (Real.pi / (1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      rw [Real.mul_self_sqrt (by positivity)]
      push_cast; ring
    rw [hpi]
    have hpi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact inv_mul_cancel₀ hpi0
  have hsq : ‖schrodingerWeylRep.proj0 groundGaussian - groundGaussian‖ ^ 2 = 0 := by
    have h := @norm_sub_sq ℂ WaveL2 _ _ _ (schrodingerWeylRep.proj0 groundGaussian) groundGaussian
    simp only [RCLike.re_to_complex] at h
    have hnormP : ‖schrodingerWeylRep.proj0 groundGaussian‖ ^ 2 = 1 := by
      have h2 : (⟪schrodingerWeylRep.proj0 groundGaussian,
          schrodingerWeylRep.proj0 groundGaussian⟫_ℂ).re =
          ‖schrodingerWeylRep.proj0 groundGaussian‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← h2, schrodingerWeylRep.inner_proj0_symm, schrodingerWeylRep.proj0_idem, hinner]
      simp
    have hre : (⟪schrodingerWeylRep.proj0 groundGaussian, groundGaussian⟫_ℂ).re = 1 := by
      rw [← inner_conj_symm, hinner]; simp
    rw [hnormP, norm_groundGaussian, hre] at h
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- **Irreducibility of the Schrödinger Weyl representation on $L^2(\mathbb{R}, \mathbb{C})$.** -/
theorem schrodingerWeylRep_isIrreducible : schrodingerWeylRep.IsIrreducible := by
  intro K hKclosed hKinv
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right
    have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hbot
    have : CompleteSpace K := hKclosed.completeSpace_coe
    let ρK : WeylRep K := {
      U a := LinearIsometryEquiv.ofLinearIsometry
        { toFun v := ⟨schrodingerWeylRep.U a v.1, by
            simpa [schrodingerWeylRep.W_zero_right] using hKinv a 0 v.1 v.2⟩
          map_add' _ _ := Subtype.ext (map_add _ _ _)
          map_smul' _ _ := Subtype.ext (map_smul _ _ _)
          norm_map' v := (schrodingerWeylRep.U a).norm_map v.1 }
        { toFun v := ⟨schrodingerWeylRep.U (-a) v.1, by
            simpa [schrodingerWeylRep.W_zero_right] using hKinv (-a) 0 v.1 v.2⟩
          map_add' _ _ := Subtype.ext (map_add _ _ _)
          map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
        (by ext v; simp [← schrodingerWeylRep.U_add, schrodingerWeylRep.U_zero])
        (by ext v; simp [← schrodingerWeylRep.U_add, schrodingerWeylRep.U_zero])
      V b := LinearIsometryEquiv.ofLinearIsometry
        { toFun v := ⟨schrodingerWeylRep.V b v.1, by
            simpa [schrodingerWeylRep.W_zero_left] using hKinv 0 b v.1 v.2⟩
          map_add' _ _ := Subtype.ext (map_add _ _ _)
          map_smul' _ _ := Subtype.ext (map_smul _ _ _)
          norm_map' v := (schrodingerWeylRep.V b).norm_map v.1 }
        { toFun v := ⟨schrodingerWeylRep.V (-b) v.1, by
            simpa [schrodingerWeylRep.W_zero_left] using hKinv 0 (-b) v.1 v.2⟩
          map_add' _ _ := Subtype.ext (map_add _ _ _)
          map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
        (by ext v; simp [← schrodingerWeylRep.V_add, schrodingerWeylRep.V_zero])
        (by ext v; simp [← schrodingerWeylRep.V_add, schrodingerWeylRep.V_zero])
      U_zero v := Subtype.ext (schrodingerWeylRep.U_zero v.1)
      U_add a b v := Subtype.ext (schrodingerWeylRep.U_add a b v.1)
      V_zero v := Subtype.ext (schrodingerWeylRep.V_zero v.1)
      V_add a b v := Subtype.ext (schrodingerWeylRep.V_add a b v.1)
      continuous_U v := (schrodingerWeylRep.continuous_U v.1).subtype_mk _
      continuous_V v := (schrodingerWeylRep.continuous_V v.1).subtype_mk _
      weyl_ccr a b v := Subtype.ext (schrodingerWeylRep.weyl_ccr a b v.1)
    }
    obtain ⟨w, hw⟩ := ρK.exists_proj0_ne_zero
    have hval_proj : ((ρK.proj0 w : K) : WaveL2) = schrodingerWeylRep.proj0 (w : WaveL2) := by
      unfold WeylRep.proj0
      rw [SetLike.val_smul]
      congr 1
      have hcomm := K.subtypeL.integral_comp_comm (ρK.integrable_W_gaussian w)
      exact hcomm.symm
    let u : WaveL2 := (ρK.proj0 w : K)
    have hu_mem : u ∈ K := (ρK.proj0 w).2
    have hu_ne : u ≠ 0 := fun h => hw (Subtype.ext h)
    have hu_fix : schrodingerWeylRep.proj0 u = u := by
      dsimp [u]
      rw [hval_proj, schrodingerWeylRep.proj0_idem]
    have hinner_ne : ⟪groundGaussian, u⟫_ℂ ≠ 0 := by
      intro h0
      have horth : ∀ a b : ℝ, ⟪schrodingerWeylRep.W a b groundGaussian, u⟫_ℂ = 0 := by
        intro a b
        rw [← hu_fix, ← proj0_groundGaussian, schrodingerWeylRep.inner_W_left,
          schrodingerWeylRep.inner_proj0_symm, schrodingerWeylRep.proj0_W_proj0,
          inner_smul_right, hu_fix, h0, mul_zero]
      have hmem : u ∈ (Submodule.span ℂ
          (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨⟨a, b⟩, rfl⟩; exact horth a b
        · simp
        · intro x y _ _ hx' hy'; rw [inner_add_left, hx', hy', add_zero]
        · intro c x _ hx'; rw [inner_smul_left, hx', mul_zero]
      have hbot' := Submodule.topologicalClosure_eq_top_iff.mp dense_span_W_groundGaussian
      rw [hbot'] at hmem
      exact hu_ne hmem
    have hψ0_mem : groundGaussian ∈ K := by
      have hu_eq : u = ⟪groundGaussian, u⟫_ℂ • groundGaussian := by
        let r : WaveL2 := u - ⟪groundGaussian, u⟫_ℂ • groundGaussian
        have hr_fix : schrodingerWeylRep.proj0 r = r := by
          change schrodingerWeylRep.proj0 (u - ⟪groundGaussian, u⟫_ℂ • groundGaussian) =
            u - ⟪groundGaussian, u⟫_ℂ • groundGaussian
          rw [sub_eq_add_neg, ← neg_one_smul ℂ (⟪groundGaussian, u⟫_ℂ • groundGaussian),
            schrodingerWeylRep.proj0_add, schrodingerWeylRep.proj0_smul,
            schrodingerWeylRep.proj0_smul, hu_fix, proj0_groundGaussian]
        have hr_orth0 : ⟪groundGaussian, r⟫_ℂ = 0 := by
          dsimp only [r]
          rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_groundGaussian]
          simp
        have hr_orth : ∀ a b : ℝ, ⟪schrodingerWeylRep.W a b groundGaussian, r⟫_ℂ = 0 := by
          intro a b
          rw [← hr_fix, ← proj0_groundGaussian, schrodingerWeylRep.inner_W_left,
            schrodingerWeylRep.inner_proj0_symm, schrodingerWeylRep.proj0_W_proj0,
            inner_smul_right, hr_fix, hr_orth0, mul_zero]
        have hmem : r ∈ (Submodule.span ℂ
            (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨⟨a, b⟩, rfl⟩; exact hr_orth a b
          · simp
          · intro x y _ _ hx' hy'; rw [inner_add_left, hx', hy', add_zero]
          · intro c x _ hx'; rw [inner_smul_left, hx', mul_zero]
        have hbot' := Submodule.topologicalClosure_eq_top_iff.mp dense_span_W_groundGaussian
        rw [hbot'] at hmem
        exact sub_eq_zero.mp hmem
      have h1 : (⟪groundGaussian, u⟫_ℂ)⁻¹ • u = groundGaussian := by
        calc (⟪groundGaussian, u⟫_ℂ)⁻¹ • u
            = (⟪groundGaussian, u⟫_ℂ)⁻¹ • (⟪groundGaussian, u⟫_ℂ • groundGaussian) := by
              rw [← hu_eq]
          _ = ((⟪groundGaussian, u⟫_ℂ)⁻¹ * ⟪groundGaussian, u⟫_ℂ) • groundGaussian := by
              rw [smul_smul]
          _ = groundGaussian := by rw [inv_mul_cancel₀ hinner_ne, one_smul]
      rw [← h1]
      exact K.smul_mem _ hu_mem
    let S_orb : Submodule ℂ WaveL2 :=
      Submodule.span ℂ (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)
    have hspan : S_orb ≤ K :=
      Submodule.span_le.mpr (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hKinv a b groundGaussian hψ0_mem)
    have hcl : S_orb.topologicalClosure ≤ K := by
      intro x hx
      exact hKclosed.closure_subset_iff.mpr hspan hx
    rw [show S_orb.topologicalClosure = ⊤ from dense_span_W_groundGaussian, top_le_iff] at hcl
    exact hcl

/-!

## D. The Stone–von Neumann theorem

-/

/-- **The Stone–von Neumann theorem (1D).** Every irreducible strongly continuous one-dimensional
Weyl representation `ρ` on a nontrivial complex Hilbert space `H` is unitarily equivalent to the
Schrödinger wave-mechanics representation `schrodingerWeylRep` on $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem stone_von_neumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (ρ : WeylRep H) (hirr : ρ.IsIrreducible) :
    Nonempty (WeylEquiv schrodingerWeylRep ρ) := by
  obtain ⟨w, hw⟩ := ρ.exists_proj0_ne_zero
  let v₀ : H := ((‖ρ.proj0 w‖ : ℝ) : ℂ)⁻¹ • ρ.proj0 w
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp [v₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hw), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv₀_fix : ρ.proj0 v₀ = v₀ := by
    dsimp [v₀]
    rw [ρ.proj0_smul, ρ.proj0_idem]
  have hinner_eq : ∀ a b c d : ℝ,
      ⟪ρ.W a b v₀, ρ.W c d v₀⟫_ℂ =
        ⟪schrodingerWeylRep.W a b groundGaussian,
          schrodingerWeylRep.W c d groundGaussian⟫_ℂ := by
    intro a b c d
    rw [ρ.inner_W_left, ρ.W_mul, inner_smul_right,
      schrodingerWeylRep.inner_W_left, schrodingerWeylRep.W_mul, inner_smul_right]
    congr 1
    rw [← hv₀_fix, ρ.inner_proj0_symm, ρ.proj0_W_proj0, inner_smul_right, hv₀_fix,
      inner_self_eq_norm_sq_to_K, hv₀_norm, inner_groundGaussian_W]
    simp
  let e : ((ℝ × ℝ) →₀ ℂ) →ₗ[ℂ] WaveL2 :=
    Finsupp.linearCombination ℂ (fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)
  let f : ((ℝ × ℝ) →₀ ℂ) →ₗ[ℂ] H :=
    Finsupp.linearCombination ℂ (fun p : ℝ × ℝ => ρ.W p.1 p.2 v₀)
  have h_dense : DenseRange e := by
    let S_orb : Submodule ℂ WaveL2 :=
      Submodule.span ℂ (Set.range fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)
    intro ψ
    have hrange : Set.range e = (S_orb : Set WaveL2) := by
      have := Finsupp.range_linearCombination ℂ
        (v := fun p : ℝ × ℝ => schrodingerWeylRep.W p.1 p.2 groundGaussian)
      exact congrArg SetLike.coe this
    rw [hrange]
    have hmem : ψ ∈ S_orb.topologicalClosure := by
      rw [show S_orb.topologicalClosure = ⊤ from dense_span_W_groundGaussian]
      trivial
    exact hmem
  have h_norm : ∀ x : (ℝ × ℝ) →₀ ℂ, ‖f x‖ = ‖e x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖e x‖ ^ 2 := by
      have h1 : (⟪f x, f x⟫_ℂ).re = ‖f x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have h2 : (⟪e x, e x⟫_ℂ).re = ‖e x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← h1, ← h2]
      congr 1
      simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hinner_eq q.1 q.2 p.1 p.2]
    nlinarith [norm_nonneg (f x), norm_nonneg (e x)]
  let T : WaveL2 →ₗᵢ[ℂ] H := f.extendOfIsometry h_dense h_norm
  have hT_W : ∀ a b : ℝ, ∀ ψ : WaveL2, T (schrodingerWeylRep.W a b ψ) = ρ.W a b (T ψ) := by
    intro a b
    have hclosed : IsClosed {ψ : WaveL2 | T (schrodingerWeylRep.W a b ψ) = ρ.W a b (T ψ)} :=
      isClosed_eq (T.continuous.comp (schrodingerWeylRep.W a b).continuous)
        ((ρ.W a b).continuous.comp T.continuous)
    intro ψ
    refine h_dense.induction ?_ hclosed ψ
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.extendOfIsometry_eq]
    have hlin : schrodingerWeylRep.W a b (e x) =
        e (x.sum fun p c =>
          Finsupp.single (a + p.1, b + p.2)
            (c * Complex.exp (I * (((b * p.1 - a * p.2 : ℝ) : ℂ) / 2)))) := by
      rw [map_finsuppSum]
      change schrodingerWeylRep.W a b
          (x.sum fun p c => c • schrodingerWeylRep.W p.1 p.2 groundGaussian) = _
      rw [map_finsuppSum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [e]
      rw [Finsupp.linearCombination_single, map_smul, schrodingerWeylRep.W_mul, smul_smul]
    have hlin_f : ρ.W a b (f x) =
        f (x.sum fun p c =>
          Finsupp.single (a + p.1, b + p.2)
            (c * Complex.exp (I * (((b * p.1 - a * p.2 : ℝ) : ℂ) / 2)))) := by
      rw [map_finsuppSum]
      change ρ.W a b (x.sum fun p c => c • ρ.W p.1 p.2 v₀) = _
      rw [map_finsuppSum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [f]
      rw [Finsupp.linearCombination_single, map_smul, ρ.W_mul, smul_smul]
    rw [hlin, LinearMap.extendOfIsometry_eq, ← hlin_f]
  have hT_surj : Function.Surjective T := by
    let K : Submodule ℂ H := T.toLinearMap.range
    have hKclosed : IsClosed (K : Set H) :=
      T.isometry.isClosedEmbedding.isClosed_range
    have hKinv : ∀ a b : ℝ, ∀ v ∈ K, ρ.W a b v ∈ K := by
      rintro a b _ ⟨ψ, rfl⟩
      exact ⟨schrodingerWeylRep.W a b ψ, hT_W a b ψ⟩
    rcases hirr K hKclosed hKinv with hbot | htop
    · exfalso
      have hv0_mem : v₀ ∈ K := by
        refine ⟨groundGaussian, ?_⟩
        have h1 : e (Finsupp.single (0, 0) 1) = groundGaussian := by
          simp [e, Finsupp.linearCombination_single, schrodingerWeylRep.W_zero_zero]
        have h2 : f (Finsupp.single (0, 0) 1) = v₀ := by
          simp [f, Finsupp.linearCombination_single, ρ.W_zero_zero]
        rw [← h1, ← h2]
        exact LinearMap.extendOfIsometry_eq f h_dense h_norm _
      rw [hbot] at hv0_mem
      have : ‖v₀‖ = 0 := by rw [hv0_mem, norm_zero]
      linarith
    · intro y
      have hy : y ∈ K := by rw [htop]; trivial
      exact hy
  let Uequiv : WaveL2 ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective T hT_surj
  refine ⟨{
    toLinearIsometryEquiv := Uequiv
    map_U := fun a ψ => by
      simpa [Uequiv, schrodingerWeylRep.W_zero_right, ρ.W_zero_right] using hT_W a 0 ψ
    map_V := fun b ψ => by
      simpa [Uequiv, schrodingerWeylRep.W_zero_left, ρ.W_zero_left] using hT_W 0 b ψ
  }⟩

/-- **Uniqueness of irreducible Weyl representations:** any two irreducible strongly continuous
1D Weyl representations on nontrivial complex Hilbert spaces are unitarily equivalent. -/
theorem weylRep_unique {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    (ρ₁ : WeylRep H₁) (ρ₂ : WeylRep H₂)
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) :
    Nonempty (WeylEquiv ρ₁ ρ₂) := by
  obtain ⟨e₁⟩ := stone_von_neumann ρ₁ h₁
  obtain ⟨e₂⟩ := stone_von_neumann ρ₂ h₂
  exact ⟨e₁.symm.trans e₂⟩

end MathlibExt.Analysis.InnerProductSpace.StoneVonNeumann
