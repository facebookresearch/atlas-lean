/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Folded singularities of a three-variable cardiac action-potential model -/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.FoldedSingularitiesWanted

/-- Capacitance, gate time constants, conductances, reversal potentials, and sigmoid parameters.
The admissibility conditions are hypotheses of `folded_singularities`. -/
structure Parameters where
  Cm : ℝ
  τf : ℝ
  τx : ℝ
  GCa : ℝ
  GK : ℝ
  ECa : ℝ
  EK : ℝ
  VTd : ℝ
  VTf : ℝ
  VTx : ℝ
  kd : ℝ
  kf : ℝ
  kx : ℝ

/-- Coordinates in the order `(V, f, x)`. -/
abbrev State := Fin 3 → ℝ

/-- Critical-manifold chart coordinates in the order `(V, x)`. -/
abbrev Chart := Fin 2 → ℝ

/-- The steady-state gate function with threshold `VT` and nonzero slope `k`. -/
def gate (VT k V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - VT) / k))

/-- The current balance `h`, before division by the membrane capacitance. -/
def current (P : Parameters) (s : State) : ℝ :=
  -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa) -
    P.GK * s 2 * (s 0 - P.EK)

/-- The slow inactivation rate `g₁`. -/
def slowF (P : Parameters) (s : State) : ℝ :=
  (gate P.VTf P.kf (s 0) - s 1) / P.τf

/-- The slow activation rate `g₂`. -/
def slowX (P : Parameters) (s : State) : ℝ :=
  (gate P.VTx P.kx (s 0) - s 2) / P.τx

/-- The full vector field in physical time. -/
def fullField (P : Parameters) (s : State) : State :=
  ![current P s / P.Cm, slowF P s, slowX P s]

/-- In fast time `τ = t / C_m`, `ε` is the capacitance; its zero value is the layer problem. -/
def fastField (P : Parameters) (ε : ℝ) (s : State) : State :=
  ![current P s, ε * slowF P s, ε * slowX P s]

/-- The singular layer problem, with voltage fast and both gates frozen. -/
def layerField (P : Parameters) (s : State) : State :=
  fastField P 0 s

/-- The equilibrium set of the layer problem. -/
def criticalManifold (P : Parameters) : Set State :=
  {s | current P s = 0}

/-- The graph `f = φ(V, x)`, used only when `G_Ca > 0` and `V ≠ E_Ca`. -/
def criticalGraph (P : Parameters) (q : Chart) : ℝ :=
  -(P.GK * q 1 * (q 0 - P.EK)) /
    (P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa))

/-- Substitution of the critical-manifold graph into the three-variable state. -/
def graphPoint (P : Parameters) (q : Chart) : State :=
  ![q 0, criticalGraph P q, q 1]

/-- The partial derivative `h_V`, holding both gates fixed. -/
def hV (P : Parameters) (s : State) : ℝ :=
  deriv (fun V => current P ![V, s 1, s 2]) (s 0)

/-- The second partial derivative `h_VV`, holding both gates fixed. -/
def hVV (P : Parameters) (s : State) : ℝ :=
  deriv (fun V => hV P ![V, s 1, s 2]) (s 0)

/-- The partial derivative `h_f`, holding voltage and activation fixed. -/
def hF (P : Parameters) (s : State) : ℝ :=
  deriv (fun f => current P ![s 0, f, s 2]) (s 1)

/-- The partial derivative `h_x`, holding voltage and inactivation fixed. -/
def hX (P : Parameters) (s : State) : ℝ :=
  deriv (fun x => current P ![s 0, s 1, x]) (s 2)

/-- The attracting part of the critical manifold. -/
def attractingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s < 0}

/-- The repelling part of the critical manifold. -/
def repellingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ 0 < hV P s}

/-- Nondegenerate folds; the second voltage derivative must be nonzero. -/
def foldSet (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s = 0 ∧ hVV P s ≠ 0}

/-- The numerator `h_f g₁ + h_x g₂`, evaluated on the graph. -/
def numerator (P : Parameters) (q : Chart) : ℝ :=
  let s := graphPoint P q
  hF P s * slowF P s + hX P s * slowX P s

/-- The desingularized chart field, including fold points. -/
def desingularizedField (P : Parameters) (q : Chart) : Chart :=
  ![numerator P q, -hV P (graphPoint P q) * slowX P (graphPoint P q)]

/-- The Jacobian of the chart field, extended from real to complex coefficients.
Differentiation includes the dependence of `criticalGraph` on both chart coordinates. -/
def chartJacobian (P : Parameters) (q : Chart) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((fderiv ℝ (desingularizedField P) q (Pi.single j 1)) i : ℂ)

/-- Both eigenvalues, counted with algebraic multiplicity, of a two-dimensional Jacobian. -/
def IsEigenvaluePair (J : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ) : Prop :=
  J.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)

/-- Ordinary singularities in the graph chart. -/
def IsOrdinary (P : Parameters) (q : Chart) : Prop :=
  q 0 ≠ P.ECa ∧ current P (graphPoint P q) = 0 ∧
    slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0

/-- Folded singularities in the graph chart. -/
def IsFolded (P : Parameters) (q : Chart) : Prop :=
  q 0 ≠ P.ECa ∧ graphPoint P q ∈ foldSet P ∧ numerator P q = 0

/-- A folded node has two real eigenvalues with positive product. -/
def IsFoldedNode (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
    IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ 0 < l₁ * l₂

/-- A folded saddle has two real eigenvalues with negative product. -/
def IsFoldedSaddle (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
    IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ l₁ * l₂ < 0

/-- A folded focus has nonreal complex-conjugate eigenvalues. -/
def IsFoldedFocus (P : Parameters) (q : Chart) : Prop :=
  IsFolded P q ∧ ∃ z : ℂ,
    IsEigenvaluePair (chartJacobian P q) z (star z) ∧ z.im ≠ 0

/-- The `(1, 2)` fast–slow analysis of the three-variable cardiac action-potential model:
the layer equilibria and graph chart, attracting and repelling parts, nondegenerate folds,
the differentiated reduced equations, the desingularized field, ordinary and folded
singularities, and the folded node, saddle and focus definitions.

The model family requires `C_m, τ_f, τ_x > 0` and `k_d, k_f, k_x ≠ 0`. The graph analysis
additionally requires `G_Ca > 0` and uses only `V ≠ E_Ca`; no sign restriction on `G_K`
or gate-range restriction is imposed. Partial derivatives hold the other original state
coordinates fixed, whereas the Jacobian differentiates the substituted chart field.
Eigenvalue pairs are specified by the full characteristic polynomial, so multiplicities
are retained. The focus eigenvalues must be nonreal, making the three classes disjoint.
Degenerate equilibria are not exhaustively classified. The reduced equations are stated
for differentiable chart curves, with the gate derivatives in physical time.

Source: P. Kügler, A. H. Erhardt and M. A. K. Bulelzai, "Early afterdepolarizations in
cardiac action potentials as mixed mode oscillations due to a folded node singularity",
PLOS ONE 13(12) (2018), e0209498, https://doi.org/10.1371/journal.pone.0209498;
Eq. (1), steady-state functions, Eqs. (3)–(11), pp. 3–8. -/
public theorem_wanted folded_singularities (P : Parameters)
    (hCm : 0 < P.Cm) (hτf : 0 < P.τf) (hτx : 0 < P.τx)
    (hkd : P.kd ≠ 0) (hkf : P.kf ≠ 0) (hkx : P.kx ≠ 0) (hGCa : 0 < P.GCa) :
    (∀ s : State, P.Cm • fullField P s = fastField P P.Cm s) ∧
    (∀ s : State,
      Filter.Tendsto (fun ε : ℝ => fastField P ε s) (nhds 0) (nhds (layerField P s))) ∧
    (∀ s : State, layerField P s = ![current P s, 0, 0] ∧
      (layerField P s = 0 ↔ s ∈ criticalManifold P)) ∧
    (∀ (V f x : ℝ), V ≠ P.ECa →
      (current P ![V, f, x] = 0 ↔ f = criticalGraph P ![V, x])) ∧
    (∀ s : State,
      (s ∈ attractingPart P ↔ current P s = 0 ∧ hV P s < 0) ∧
      (s ∈ repellingPart P ↔ current P s = 0 ∧ 0 < hV P s) ∧
      (s ∈ foldSet P ↔ current P s = 0 ∧ hV P s = 0 ∧ hVV P s ≠ 0)) ∧
    (∀ (q : ℝ → Chart) (v : Chart) (t : ℝ),
      q t 0 ≠ P.ECa → HasDerivAt q v t →
      ((HasDerivAt (fun u => criticalGraph P (q u)) (slowF P (graphPoint P (q t))) t ∧
          v 1 = slowX P (graphPoint P (q t))) ↔
        (-hV P (graphPoint P (q t)) * v 0 = numerator P (q t) ∧
          v 1 = slowX P (graphPoint P (q t))))) ∧
    (∀ q : Chart, q 0 ≠ P.ECa →
      DifferentiableAt ℝ (desingularizedField P) q ∧
      desingularizedField P q =
        ![hF P (graphPoint P q) * slowF P (graphPoint P q) +
            hX P (graphPoint P q) * slowX P (graphPoint P q),
          -hV P (graphPoint P q) * slowX P (graphPoint P q)]) ∧
    (∀ q : Chart, q 0 ≠ P.ECa →
      (IsOrdinary P q ↔ current P (graphPoint P q) = 0 ∧
        slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0) ∧
      (IsOrdinary P q ↔ fullField P (graphPoint P q) = 0) ∧
      (IsOrdinary P q → desingularizedField P q = 0) ∧
      (IsFolded P q ↔ graphPoint P q ∈ foldSet P ∧ numerator P q = 0) ∧
      (IsFolded P q → desingularizedField P q = 0)) ∧
    (∀ q : Chart,
      (IsFoldedNode P q ↔ IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ 0 < l₁ * l₂) ∧
      (IsFoldedSaddle P q ↔ IsFolded P q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian P q) l₁ l₂ ∧ l₁ * l₂ < 0) ∧
      (IsFoldedFocus P q ↔ IsFolded P q ∧ ∃ z : ℂ,
        IsEigenvaluePair (chartJacobian P q) z (star z) ∧ z.im ≠ 0) ∧
      ¬ (IsFoldedNode P q ∧ IsFoldedSaddle P q) ∧
      ¬ (IsFoldedNode P q ∧ IsFoldedFocus P q) ∧
      ¬ (IsFoldedSaddle P q ∧ IsFoldedFocus P q))

end WantedExt.Biology.FoldedSingularitiesWanted
