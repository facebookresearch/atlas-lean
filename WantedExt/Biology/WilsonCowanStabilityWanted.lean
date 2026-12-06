/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace WantedExt.Biology.WilsonCowanStabilityWanted

open scoped BigOperators ContDiff Matrix.Norms.Elementwise
open Polynomial

noncomputable section

/-- Independent entries of a symmetric correlation matrix, including its diagonal. -/
abbrev CorrelationIndex (M : ℕ) := {p : Fin M × Fin M // p.1 ≤ p.2}

/-- Coordinates for mean activities and symmetric correlations. -/
abbrev MomentIndex (M : ℕ) := Fin M ⊕ CorrelationIndex M

/-- The total input current `s_i = Σ_j w_ij ν_j + I_i` to population `i` (Touboul and Ermentrout
(2011), eq. (5)). -/
def input (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (I ν : Fin M → ℝ) (i : Fin M) : ℝ :=
  (∑ j, w i j * ν j) + I i

/-- The Wilson–Cowan vector field `ν_i ↦ -α_i ν_i + f_i(Σ_j w_ij ν_j + I_i)`. Touboul and Ermentrout
(2011), eq. (1), write this field for relaxation rates `α_i > 0` and gains `f_i`, typically
sigmoidal. -/
def wcField (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ)
    (f : Fin M → ℝ → ℝ) (ν : Fin M → ℝ) (i : Fin M) : ℝ :=
  -α i * ν i + f i (input M w I ν i)

/-- The symmetric correlation matrix represented by the independent correlation coordinates. -/
def correlation (M : ℕ) (x : MomentIndex M → ℝ) (i j : Fin M) : ℝ :=
  if h : i ≤ j then x (.inr ⟨(i, j), h⟩)
  else x (.inr ⟨(j, i), le_of_lt (lt_of_not_ge h)⟩)

/-- The infinite-size second-order moment field, with symmetric correlations `Δ_ij = Δ_ji`: the mean
component is `-α_i ν_i + f_i(s_i) + ½ f_i''(s_i) Σ_k Σ_l w_ik w_il Δ_kl` and the correlation
component is `-(α_i + α_j) Δ_ij + Σ_k (f_i'(s_i) w_ik Δ_kj + f_j'(s_j) w_jk Δ_ki)`, with `s_i` the
input current. Touboul and Ermentrout (2011), eq. (7), for relaxation rates `α_i > 0` and
twice-differentiable, typically sigmoidal gains; here a gain's derivatives are taken as `0` where it
is not differentiable. -/
def momentField (M : ℕ) (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ)
    (f : Fin M → ℝ → ℝ) (x : MomentIndex M → ℝ) : MomentIndex M → ℝ
  | .inl i => wcField M w α I f (x ∘ Sum.inl) i +
      (1 / 2 : ℝ) * deriv (deriv (f i)) (input M w I (x ∘ Sum.inl) i) *
        ∑ k, ∑ l, w i k * w i l * correlation M x k l
  | .inr p =>
      let i := p.val.1
      let j := p.val.2
      (-(α i + α j) * correlation M x i j + ∑ k,
        (deriv (f i) (input M w I (x ∘ Sum.inl) i) * w i k * correlation M x k j +
          deriv (f j) (input M w I (x ∘ Sum.inl) j) * w j k * correlation M x k i))

/-- Embed a mean activity vector with identically zero correlations. -/
def uncorrelated (M : ℕ) (ν : Fin M → ℝ) : MomentIndex M → ℝ
  | .inl i => ν i
  | .inr _ => 0

/-- The matrix of the actual Fréchet derivative in the coordinate basis (`0` where the map is not
differentiable). -/
def jacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- Characteristic polynomial after complexifying a real matrix. -/
def characteristic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℂ[X] :=
  (A.map Complex.ofReal).charpoly

/-- Exponential equilibrium stability criterion of Touboul and Ermentrout (2011) (proof of Theorem
1): all roots have negative real part. -/
def EquilibriumStable (p : ℂ[X]) : Prop :=
  ∀ z : ℂ, p.IsRoot z → z.re < 0

/-- Exponential instability criterion for equilibria: some root has positive real part. -/
def EquilibriumUnstable (p : ℂ[X]) : Prop :=
  ∃ z : ℂ, p.IsRoot z ∧ 0 < z.re

/-- The neutral spectral criterion of Touboul and Ermentrout (2011) (proof of Theorem 1): no root
has positive real part and some root lies on the imaginary axis. It asserts no nonlinear or
boundedness conclusion. -/
def EquilibriumNeutral (p : ℂ[X]) : Prop :=
  (∀ z : ℂ, p.IsRoot z → z.re ≤ 0) ∧ ∃ z : ℂ, p.IsRoot z ∧ z.re = 0

/-- Exponential instability criterion for a monodromy matrix: some multiplier lies outside the
closed unit disk. -/
def CycleUnstable (p : ℂ[X]) : Prop :=
  ∃ z : ℂ, p.IsRoot z ∧ 1 < ‖z‖

/-- Neutral Floquet criterion: no multiplier outside the unit disk, and one on its boundary. -/
def CycleNeutral (p : ℂ[X]) : Prop :=
  (∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) ∧ ∃ z : ℂ, p.IsRoot z ∧ ‖z‖ = 1

/-- Exponential orbital stability: a simple phase multiplier and strictly contracting others. -/
def CycleStable (p : ℂ[X]) : Prop :=
  ∃ q : ℂ[X], p = (X - C 1) * q ∧ ∀ z : ℂ, q.IsRoot z → ‖z‖ < 1

/-- Identity-initialized fundamental matrix for the specified linear variational equation. -/
def IsFundamental {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Φ : ℝ → Matrix ι ι ℝ) : Prop :=
  Φ 0 = 1 ∧ IsIntegralCurve Φ (fun t Y => A t * Y)

/-- **Stability of uncorrelated Wilson–Cowan solutions.** Take at least one population,
positive relaxation rates `α_i` and smooth gains. Every WC solution on any time
set lifts to the infinite-size moment model. At every moment state, the correlation field is
`A * Δ + Δ * A.transpose`, where `A` is the WC Jacobian at the mean coordinates (Lemma 1;
its entries carry `f_i'(Σ_k w_ik x_k + I_i)`, with the input `I_i` of eq. (5) that Lemma 1
leaves implicit).
Zero-correlation equilibria have the same three
spectral stability classifications and have the WC eigenvalues together with their unordered
pairwise sums, counted with multiplicity. For nonconstant periodic solutions, instability is
preserved; a stable WC cycle has neutral Floquet stability in the moment model, and no
zero-correlation cycle is exponentially orbitally stable. Its phase tangent supplies a nonzero
unit-multiplier direction for the induced correlation evolution.

Correlations are symmetric: there are `M * (M + 1) / 2` independent entries. Thus pairwise
sums are indexed by `i ≤ j`; the source's full-matrix vectorization has extra copies of the
same spectral values. In particular, `M = 1` gives `λ, 2λ`, with
`λ = -α + w * f'(w * ν + I)`, and `M = 2` with WC eigenvalues `±iω` gives
`±iω, ±2iω, 0`, counted with multiplicity. Smooth gains suffice for this result; the source
calls their sigmoid shape typical and imposes no particular sigmoid formula here.

"Neutral" follows the source's spectral definition, not nonlinear Lyapunov stability.
Cycle stability is orbital: the phase multiplier is removed before testing contraction.
The positive period and nonzero phase tangent exclude equilibria masquerading as cycles.

Source: J. D. Touboul and G. B. Ermentrout, "Finite-size and correlation-induced effects in
mean-field dynamics", Journal of Computational Neuroscience 31 (2011), 453–484,
Theorem 1 and its proof, Lemma 1, and Proposition 1;
https://doi.org/10.1007/s10827-011-0320-5, preprint https://arxiv.org/abs/1008.2839. -/
public theorem_wanted uncorrelated_stability (M : ℕ) (hM : 0 < M)
    (w : Matrix (Fin M) (Fin M) ℝ) (α I : Fin M → ℝ) (f : Fin M → ℝ → ℝ)
    (hα : ∀ i, 0 < α i) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    let F := wcField M w α I f
    let G := momentField M w α I f
    (∀ ν : Fin M → ℝ, ∀ i j,
      jacobian F ν i j = (if i = j then -α i else 0) +
        deriv (f i) (input M w I ν i) * w i j) ∧
    (∀ (x : MomentIndex M → ℝ) (p : CorrelationIndex M),
      let A := jacobian F (x ∘ Sum.inl)
      let Δ := Matrix.of (correlation M x)
      G x (.inr p) = (A * Δ + Δ * A.transpose) p.val.1 p.val.2) ∧
    (∀ (U : Set ℝ) (ν : ℝ → Fin M → ℝ),
      IsIntegralCurveOn ν (fun _ => F) U →
      IsIntegralCurveOn (fun s => uncorrelated M (ν s)) (fun _ => G) U) ∧
    (∀ ν : Fin M → ℝ, (G (uncorrelated M ν) = 0 ↔ F ν = 0) ∧
      (F ν = 0 →
        let p := characteristic (jacobian F ν)
        let q := characteristic (jacobian G (uncorrelated M ν))
        (EquilibriumStable q ↔ EquilibriumStable p) ∧
        (EquilibriumUnstable q ↔ EquilibriumUnstable p) ∧
        (EquilibriumNeutral q ↔ EquilibriumNeutral p) ∧
        ∃ lam : Fin M → ℂ,
          p = ∏ i, (X - C (lam i)) ∧
          q = (∏ i, (X - C (lam i))) *
            ∏ ij : CorrelationIndex M, (X - C (lam ij.val.1 + lam ij.val.2)))) ∧
    (∀ (T : ℝ) (ν : ℝ → Fin M → ℝ), 0 < T → Function.Periodic ν T →
      (∃ s t, ν s ≠ ν t) → IsIntegralCurve ν (fun _ => F) → F (ν 0) ≠ 0 →
      ∀ (Φ : ℝ → Matrix (Fin M) (Fin M) ℝ)
        (Ξ : ℝ → Matrix (MomentIndex M) (MomentIndex M) ℝ),
      IsFundamental (fun t => jacobian F (ν t)) Φ →
      IsFundamental (fun t => jacobian G (uncorrelated M (ν t))) Ξ →
      let p := characteristic (Φ T)
      let q := characteristic (Ξ T)
      (CycleUnstable q ↔ CycleUnstable p) ∧
      (CycleStable p → CycleNeutral q) ∧
      (CycleNeutral p → CycleNeutral q) ∧
      ¬CycleStable q ∧
      (∃ r : ℂ[X], q = (X - C 1) ^ 2 * r) ∧
      let v := F (ν 0)
      Matrix.IsSymm (Matrix.vecMulVec v v) ∧ Matrix.vecMulVec v v ≠ 0 ∧
      Φ T * Matrix.vecMulVec v v * (Φ T).transpose = Matrix.vecMulVec v v)

end

end WantedExt.Biology.WilsonCowanStabilityWanted
