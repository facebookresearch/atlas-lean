/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Folded singularities of a three-variable cardiac action-potential model

The `(1, 2)` fast–slow analysis of the three-variable cardiac action-potential model:
the steady-state gates, current balance and slow rates, the full, fast and layer fields,
the critical manifold with its graph chart over `{V ≠ E_Ca}` (requiring `G_Ca > 0`),
the attracting and repelling parts, the nondegenerate fold set, the desingularized
chart field and its Jacobian, ordinary and folded singularities, and the folded node,
saddle and focus classes.
The main theorem `folded_singularities` proves the fast-time scaling and singular limit,
the layer equilibria, the graph chart, the attracting, repelling and fold-set
characterizations, the equivalence between the reduced equations and the desingularized
form along differentiable chart curves at points with `V ≠ E_Ca`, the desingularized
field, the ordinary and folded singularity clauses, and the folded node, saddle and
focus characterizations with their pairwise disjointness.

Source: P. Kügler, A. H. Erhardt and M. A. K. Bulelzai, "Early afterdepolarizations in
cardiac action potentials as mixed mode oscillations due to a folded node singularity",
PLOS ONE 13(12) (2018), e0209498, https://doi.org/10.1371/journal.pone.0209498;
Eq. (1), steady-state functions, Eqs. (3)–(11), pp. 3–8.
-/

open Topology Filter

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

/-- The steady-state gate function `1 / (1 + exp ((V - VT) / k))` with threshold `VT` and slope `k`,
as in the steady-state functions of Kügler, Erhardt and Bulelzai (2018, p. 4). -/
def gate (VT k V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - VT) / k))

/-- The current balance `h(V, f, x) = -G_Ca d_inf(V) f (V - E_Ca) - G_K x (V - E_K)`, with `d_inf =
gate V_Td k_d`, so that `C_m dV/dt = h` (Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def current (P : Parameters) (s : State) : ℝ :=
  -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa) -
    P.GK * s 2 * (s 0 - P.EK)

/-- The slow inactivation rate `g₁(V, f, x) = (f_inf(V) - f) / τ_f`, with `f_inf = gate V_Tf k_f`
(Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def slowF (P : Parameters) (s : State) : ℝ :=
  (gate P.VTf P.kf (s 0) - s 1) / P.τf

/-- The slow activation rate `g₂(V, f, x) = (x_inf(V) - x) / τ_x`, with `x_inf = gate V_Tx k_x`
(Kügler, Erhardt and Bulelzai 2018, Eq. (1)). -/
def slowX (P : Parameters) (s : State) : ℝ :=
  (gate P.VTx P.kx (s 0) - s 2) / P.τx

/-- The full vector field `(h / C_m, g₁, g₂)` of the model in physical time `t` (Kügler, Erhardt and
Bulelzai 2018, Eq. (1)). -/
def fullField (P : Parameters) (s : State) : State :=
  ![current P s / P.Cm, slowF P s, slowX P s]

/-- The vector field `(h, ε g₁, ε g₂)` of the model in fast time `τ = t / C_m`, where `ε` stands for
the capacitance `C_m`; at `ε = 0` it is the layer problem (Kügler, Erhardt and Bulelzai 2018, Eq.
(3)). -/
def fastField (P : Parameters) (ε : ℝ) (s : State) : State :=
  ![current P s, ε * slowF P s, ε * slowX P s]

/-- The singular layer problem `(h, 0, 0)`: `dV/dτ = h(V, f, x)` with both gates frozen (`df/dτ =
dx/dτ = 0`) (Kügler, Erhardt and Bulelzai 2018, Eq. (3)). -/
def layerField (P : Parameters) (s : State) : State :=
  fastField P 0 s

/-- The equilibrium set of the layer problem. -/
def criticalManifold (P : Parameters) : Set State :=
  {s | current P s = 0}

/-- The graph `f = φ(V, x) = -G_K x (V - E_K) / (G_Ca d_inf(V) (V - E_Ca))` of the critical
manifold, valid when `G_Ca > 0` and `V ≠ E_Ca` (Kügler, Erhardt and Bulelzai 2018, Eq. (11)). -/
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

/-- The attracting part `{s ∈ C_0 | h_V(s) < 0}` of the critical manifold, the union of the sheets
`S_a^+` and `S_a^-` (Kügler, Erhardt and Bulelzai 2018, p. 5). -/
def attractingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s < 0}

/-- The repelling part `S_r = {s ∈ C_0 | h_V(s) > 0}` of the critical manifold (Kügler, Erhardt and
Bulelzai 2018, p. 5). -/
def repellingPart (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ 0 < hV P s}

/-- The fold set `F = {s ∈ C_0 | h_V(s) = 0, h_VV(s) ≠ 0}`: points of the critical manifold where
`h_V` vanishes, with nonzero second voltage derivative (Kügler, Erhardt and Bulelzai 2018, Eq. (7)).
-/
def foldSet (P : Parameters) : Set State :=
  {s | s ∈ criticalManifold P ∧ hV P s = 0 ∧ hVV P s ≠ 0}

/-- The numerator `h_f g₁ + h_x g₂`, evaluated on the graph. -/
def numerator (P : Parameters) (q : Chart) : ℝ :=
  let s := graphPoint P q
  hF P s * slowF P s + hX P s * slowX P s

/-- The desingularized chart field `(h_f g₁ + h_x g₂, -h_V g₂)` evaluated on the graph `f = φ(V,
x)`, defined at fold points too (Kügler, Erhardt and Bulelzai 2018, Eqs. (9) and (14)). -/
def desingularizedField (P : Parameters) (q : Chart) : Chart :=
  ![numerator P q, -hV P (graphPoint P q) * slowX P (graphPoint P q)]

/-- The Jacobian of the chart field, extended from real to complex coefficients.
Differentiation includes the dependence of `criticalGraph` on both chart coordinates. -/
def chartJacobian (P : Parameters) (q : Chart) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ((fderiv ℝ (desingularizedField P) q (Pi.single j 1)) i : ℂ)

/-- Both eigenvalues, counted with algebraic multiplicity, of a two-dimensional Jacobian. -/
def IsEigenvaluePair (J : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ) : Prop :=
  J.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)

/-- Ordinary singularities in the graph chart: chart points `(V, x)` with `V ≠ E_Ca` at which `h`,
`g₁` and `g₂` all vanish at `(V, φ(V, x), x)`, i.e. equilibria of the full model (Kügler, Erhardt
and Bulelzai 2018, p. 7). -/
def IsOrdinary (P : Parameters) (q : Chart) : Prop :=
  q 0 ≠ P.ECa ∧ current P (graphPoint P q) = 0 ∧
    slowF P (graphPoint P q) = 0 ∧ slowX P (graphPoint P q) = 0

/-- Folded singularities in the graph chart: chart points `(V, x)` with `V ≠ E_Ca` whose lift `(V,
φ(V, x), x)` lies in the fold set and satisfies `h_f g₁ + h_x g₂ = 0` (Kügler, Erhardt and Bulelzai
2018, Eq. (10)). -/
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

private theorem gate_pos (VT k V : ℝ) : 0 < gate VT k V := by
  simp only [gate, one_div_pos]
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le

private theorem gate_ne_zero (VT k V : ℝ) : gate VT k V ≠ 0 :=
  ne_of_gt (gate_pos VT k V)

/-- Derivative of the gate sigmoid, as produced by the quotient rule. -/
private def gateDeriv (VT k V : ℝ) : ℝ :=
  (0 * (1 + Real.exp ((V - VT) / k)) - 1 * (Real.exp ((V - VT) / k) * (1 / k))) /
    (1 + Real.exp ((V - VT) / k)) ^ 2

private theorem gate_hasDerivAt (VT k V : ℝ) :
    HasDerivAt (fun V => gate VT k V) (gateDeriv VT k V) V := by
  have h1 : HasDerivAt (fun V : ℝ => (V - VT) / k) (1 / k) V :=
    ((hasDerivAt_id' V).sub_const VT).div_const k
  have h2 : HasDerivAt (fun V : ℝ => Real.exp ((V - VT) / k))
      (Real.exp ((V - VT) / k) * (1 / k)) V := h1.exp
  have h3 : HasDerivAt (fun V : ℝ => 1 + Real.exp ((V - VT) / k))
      (Real.exp ((V - VT) / k) * (1 / k)) V := h2.const_add 1
  have hne : (1 : ℝ) + Real.exp ((V - VT) / k) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le)
  change HasDerivAt (fun V => 1 / (1 + Real.exp ((V - VT) / k))) (gateDeriv VT k V) V
  simp only [gateDeriv]
  exact (hasDerivAt_const V (1 : ℝ)).fun_div h3 hne

private theorem gate_differentiableAt (VT k V : ℝ) :
    DifferentiableAt ℝ (fun V => gate VT k V) V :=
  (gate_hasDerivAt VT k V).differentiableAt

private theorem exp_affine_differentiableAt (VT k V : ℝ) :
    DifferentiableAt ℝ (fun V : ℝ => Real.exp ((V - VT) / k)) V := by
  have h1 : HasDerivAt (fun V : ℝ => (V - VT) / k) (1 / k) V :=
    ((hasDerivAt_id' V).sub_const VT).div_const k
  have hexp : DifferentiableAt ℝ Real.exp ((V - VT) / k) :=
    (Real.hasDerivAt_exp ((V - VT) / k)).differentiableAt
  have h1d : DifferentiableAt ℝ (fun V : ℝ => (V - VT) / k) V := h1.differentiableAt
  have h := hexp.comp V h1d
  simpa [Function.comp_def] using h

private theorem gateDeriv_differentiableAt (VT k V : ℝ) :
    DifferentiableAt ℝ (fun V => gateDeriv VT k V) V := by
  have he : DifferentiableAt ℝ (fun V : ℝ => Real.exp ((V - VT) / k)) V :=
    exp_affine_differentiableAt VT k V
  have h1e : DifferentiableAt ℝ (fun V : ℝ => 1 + Real.exp ((V - VT) / k)) V :=
    he.const_add 1
  have hnum : DifferentiableAt ℝ (fun V : ℝ => 0 * (1 + Real.exp ((V - VT) / k)) -
      1 * (Real.exp ((V - VT) / k) * (1 / k))) V :=
    (h1e.const_mul 0).sub ((he.mul (differentiableAt_const (1 / k))).const_mul 1)
  have hden : DifferentiableAt ℝ
      (fun V : ℝ => ((1 + Real.exp ((V - VT) / k)) ^ 2 : ℝ)) V := by
    have h := h1e.mul h1e
    have h2 : (fun V : ℝ => ((1 + Real.exp ((V - VT) / k)) ^ 2 : ℝ))
        = (fun V : ℝ => 1 + Real.exp ((V - VT) / k)) *
          (fun V : ℝ => 1 + Real.exp ((V - VT) / k)) := by
      funext V
      simp [pow_two, Pi.mul_apply]
    rw [h2]
    exact h
  have hden_ne : ((1 : ℝ) + Real.exp ((V - VT) / k)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.exp_pos _).le))
  change DifferentiableAt ℝ (fun V => (0 * (1 + Real.exp ((V - VT) / k)) -
      1 * (Real.exp ((V - VT) / k) * (1 / k))) /
      (1 + Real.exp ((V - VT) / k)) ^ 2) V
  simp only [div_eq_mul_inv]
  exact hnum.mul (hden.inv hden_ne)

private theorem gate_state_diff (VT k : ℝ) (s : State) :
    DifferentiableAt ℝ (fun s : State => gate VT k (s 0)) s := by
  have d0 : DifferentiableAt ℝ (fun s : State => s 0) s := differentiableAt_apply 0 s
  have h := (gate_differentiableAt VT k (s 0)).comp s d0
  simpa [Function.comp_def] using h

private theorem gate_chart_diff (VT k : ℝ) (q : Chart) :
    DifferentiableAt ℝ (fun q : Chart => gate VT k (q 0)) q := by
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have h := (gate_differentiableAt VT k (q 0)).comp q d0
  simpa [Function.comp_def] using h

private theorem gateDeriv_chart_diff (VT k : ℝ) (q : Chart) :
    DifferentiableAt ℝ (fun q : Chart => gateDeriv VT k (q 0)) q := by
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have h := (gateDeriv_differentiableAt VT k (q 0)).comp q d0
  simpa [Function.comp_def] using h

private theorem criticalGraph_differentiableAt (P : Parameters) (q : Chart)
    (hne : q 0 ≠ P.ECa) (hGCa : 0 < P.GCa) :
    DifferentiableAt ℝ (criticalGraph P) q := by
  have hGCa' : P.GCa ≠ 0 := ne_of_gt hGCa
  have hd : gate P.VTd P.kd (q 0) ≠ 0 := gate_ne_zero _ _ _
  have hsub : q 0 - P.ECa ≠ 0 := sub_ne_zero.mpr hne
  have hden_ne : P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGCa' hd) hsub
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have d1 : DifferentiableAt ℝ (fun q : Chart => q 1) q := differentiableAt_apply 1 q
  have dg : DifferentiableAt ℝ (fun q : Chart => gate P.VTd P.kd (q 0)) q :=
    gate_chart_diff P.VTd P.kd q
  have hsubEK : DifferentiableAt ℝ (fun q : Chart => q 0 - P.EK) q :=
    d0.sub (differentiableAt_const P.EK)
  have hsubCa : DifferentiableAt ℝ (fun q : Chart => q 0 - P.ECa) q :=
    d0.sub (differentiableAt_const P.ECa)
  have hGKx : DifferentiableAt ℝ (fun q : Chart => P.GK * q 1) q :=
    d1.const_mul P.GK
  have hnum0 : DifferentiableAt ℝ (fun q : Chart => P.GK * q 1 * (q 0 - P.EK)) q :=
    hGKx.mul hsubEK
  have hnum : DifferentiableAt ℝ
      (fun q : Chart => -(P.GK * q 1 * (q 0 - P.EK))) q := hnum0.neg
  have hGCad : DifferentiableAt ℝ (fun q : Chart => P.GCa * gate P.VTd P.kd (q 0)) q :=
    dg.const_mul P.GCa
  have hden : DifferentiableAt ℝ
      (fun q : Chart => P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa)) q :=
    hGCad.mul hsubCa
  change DifferentiableAt ℝ (fun q : Chart => -(P.GK * q 1 * (q 0 - P.EK)) /
      (P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa))) q
  simp only [div_eq_mul_inv]
  exact hnum.mul (hden.inv hden_ne)

private theorem current_differentiableAt (P : Parameters) (s : State) :
    DifferentiableAt ℝ (current P) s := by
  have d0 : DifferentiableAt ℝ (fun s : State => s 0) s := differentiableAt_apply 0 s
  have d1 : DifferentiableAt ℝ (fun s : State => s 1) s := differentiableAt_apply 1 s
  have d2 : DifferentiableAt ℝ (fun s : State => s 2) s := differentiableAt_apply 2 s
  have dg : DifferentiableAt ℝ (fun s : State => gate P.VTd P.kd (s 0)) s :=
    gate_state_diff P.VTd P.kd s
  have hsubCa : DifferentiableAt ℝ (fun s : State => s 0 - P.ECa) s :=
    d0.sub (differentiableAt_const P.ECa)
  have hsubK : DifferentiableAt ℝ (fun s : State => s 0 - P.EK) s :=
    d0.sub (differentiableAt_const P.EK)
  have t1a : DifferentiableAt ℝ (fun s : State => -P.GCa * gate P.VTd P.kd (s 0)) s :=
    dg.const_mul (-P.GCa)
  have t1b : DifferentiableAt ℝ
      (fun s : State => -P.GCa * gate P.VTd P.kd (s 0) * s 1) s := t1a.mul d1
  have t1 : DifferentiableAt ℝ (fun s : State =>
      -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa)) s := t1b.mul hsubCa
  have u1 : DifferentiableAt ℝ (fun s : State => P.GK * s 2) s := d2.const_mul P.GK
  have t2 : DifferentiableAt ℝ (fun s : State => P.GK * s 2 * (s 0 - P.EK)) s :=
    u1.mul hsubK
  change DifferentiableAt ℝ (fun s : State => -P.GCa * gate P.VTd P.kd (s 0) * s 1 *
      (s 0 - P.ECa) - P.GK * s 2 * (s 0 - P.EK)) s
  exact t1.sub t2

private theorem hF_eq (P : Parameters) (s : State) :
    hF P s = -P.GCa * gate P.VTd P.kd (s 0) * (s 0 - P.ECa) := by
  have hfun : (fun f => current P ![s 0, f, s 2])
      = (fun f => (-P.GCa * gate P.VTd P.kd (s 0) * (s 0 - P.ECa)) * f -
        P.GK * s 2 * (s 0 - P.EK)) := by
    funext f
    have e0 : (![s 0, f, s 2] : State) 0 = s 0 := by simp
    have e1 : (![s 0, f, s 2] : State) 1 = f := by simp
    have e2 : (![s 0, f, s 2] : State) 2 = s 2 := by simp
    simp only [current, e0, e1, e2]
    ring
  have hderiv := ((hasDerivAt_id' (s 1)).const_mul
    (-P.GCa * gate P.VTd P.kd (s 0) * (s 0 - P.ECa))).sub_const
    (P.GK * s 2 * (s 0 - P.EK))
  simp only [hF, hfun]
  have hd : deriv (fun f => (-P.GCa * gate P.VTd P.kd (s 0) * (s 0 - P.ECa)) * f -
      P.GK * s 2 * (s 0 - P.EK)) (s 1) = _ := hderiv.deriv
  linear_combination hd

private theorem hX_eq (P : Parameters) (s : State) :
    hX P s = -P.GK * (s 0 - P.EK) := by
  have hfun : (fun x => current P ![s 0, s 1, x])
      = (fun x => -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa) -
        P.GK * (s 0 - P.EK) * x) := by
    funext x
    have e0 : (![s 0, s 1, x] : State) 0 = s 0 := by simp
    have e1 : (![s 0, s 1, x] : State) 1 = s 1 := by simp
    have e2 : (![s 0, s 1, x] : State) 2 = x := by simp
    simp only [current, e0, e1, e2]
    ring
  have hderiv := (hasDerivAt_const (s 2)
    (-P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa))).sub
    ((hasDerivAt_id' (s 2)).const_mul (P.GK * (s 0 - P.EK)))
  simp only [hX, hfun]
  have hd : deriv (fun x => -P.GCa * gate P.VTd P.kd (s 0) * s 1 * (s 0 - P.ECa) -
      P.GK * (s 0 - P.EK) * x) (s 2) = _ := hderiv.deriv
  linear_combination hd

private theorem hV_eq (P : Parameters) (s : State) :
    hV P s = -P.GCa * s 1 * (gateDeriv P.VTd P.kd (s 0) * (s 0 - P.ECa) +
      gate P.VTd P.kd (s 0)) - P.GK * s 2 := by
  have hg : HasDerivAt (fun V : ℝ => gate P.VTd P.kd V)
      (gateDeriv P.VTd P.kd (s 0)) (s 0) := gate_hasDerivAt _ _ _
  have hsubCa : HasDerivAt (fun V : ℝ => V - P.ECa) 1 (s 0) :=
    (hasDerivAt_id' (s 0)).sub_const P.ECa
  have hsubK : HasDerivAt (fun V : ℝ => V - P.EK) 1 (s 0) :=
    (hasDerivAt_id' (s 0)).sub_const P.EK
  have a1 : HasDerivAt (fun V : ℝ => -P.GCa * gate P.VTd P.kd V)
      (-P.GCa * gateDeriv P.VTd P.kd (s 0)) (s 0) := hg.const_mul (-P.GCa)
  have a2 := a1.mul (hasDerivAt_const (s 0) (s 1))
  have a3 := a2.mul hsubCa
  have b1 : HasDerivAt (fun _ : ℝ => P.GK * s 2) 0 (s 0) :=
    hasDerivAt_const (s 0) (P.GK * s 2)
  have b2 := b1.mul hsubK
  have hderiv := a3.sub b2
  have hfun : (fun V => current P ![V, s 1, s 2])
      = (fun V => -P.GCa * gate P.VTd P.kd V * s 1 * (V - P.ECa) -
        P.GK * s 2 * (V - P.EK)) := by
    funext V
    have e0 : (![V, s 1, s 2] : State) 0 = V := by simp
    have e1 : (![V, s 1, s 2] : State) 1 = s 1 := by simp
    have e2 : (![V, s 1, s 2] : State) 2 = s 2 := by simp
    simp only [current, e0, e1, e2]
  simp only [hV, hfun]
  have hd : deriv (fun V => -P.GCa * gate P.VTd P.kd V * s 1 * (V - P.ECa) -
      P.GK * s 2 * (V - P.EK)) (s 0) = _ := hderiv.deriv
  simp only [Pi.mul_apply] at hd
  linear_combination hd

private theorem slowF_graph_diff (P : Parameters) (q : Chart)
    (hne : q 0 ≠ P.ECa) (hGCa : 0 < P.GCa) :
    DifferentiableAt ℝ (fun q : Chart => slowF P (graphPoint P q)) q := by
  have hφ := criticalGraph_differentiableAt P q hne hGCa
  have dg : DifferentiableAt ℝ (fun q : Chart => gate P.VTf P.kf (q 0)) q :=
    gate_chart_diff P.VTf P.kf q
  have e0 : ∀ q_ : Chart, (graphPoint P q_) 0 = q_ 0 := fun q_ => by simp [graphPoint]
  have e1 : ∀ q_ : Chart, (graphPoint P q_) 1 = criticalGraph P q_ := fun q_ => by
    simp [graphPoint]
  have h := (dg.sub hφ).mul (differentiableAt_const (P.τf⁻¹))
  simp only [slowF, e0, e1, div_eq_mul_inv]
  exact h

private theorem slowX_graph_diff (P : Parameters) (q : Chart) :
    DifferentiableAt ℝ (fun q : Chart => slowX P (graphPoint P q)) q := by
  have dg : DifferentiableAt ℝ (fun q : Chart => gate P.VTx P.kx (q 0)) q :=
    gate_chart_diff P.VTx P.kx q
  have d1 : DifferentiableAt ℝ (fun q : Chart => q 1) q := differentiableAt_apply 1 q
  have e0 : ∀ q_ : Chart, (graphPoint P q_) 0 = q_ 0 := fun q_ => by simp [graphPoint]
  have e2 : ∀ q_ : Chart, (graphPoint P q_) 2 = q_ 1 := fun q_ => by simp [graphPoint]
  have h := (dg.sub d1).mul (differentiableAt_const (P.τx⁻¹))
  simp only [slowX, e0, e2, div_eq_mul_inv]
  exact h

private theorem hF_graph_diff (P : Parameters) (q : Chart) :
    DifferentiableAt ℝ (fun q : Chart => hF P (graphPoint P q)) q := by
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have dg : DifferentiableAt ℝ (fun q : Chart => gate P.VTd P.kd (q 0)) q :=
    gate_chart_diff P.VTd P.kd q
  have hsub : DifferentiableAt ℝ (fun q : Chart => q 0 - P.ECa) q :=
    d0.sub (differentiableAt_const P.ECa)
  have t1 : DifferentiableAt ℝ (fun q : Chart => -P.GCa * gate P.VTd P.kd (q 0)) q :=
    dg.const_mul (-P.GCa)
  have t2 : DifferentiableAt ℝ (fun q : Chart =>
      -P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa)) q := t1.mul hsub
  have e0 : ∀ q_ : Chart, (graphPoint P q_) 0 = q_ 0 := fun q_ => by simp [graphPoint]
  simp only [hF_eq, e0]
  exact t2

private theorem hX_graph_diff (P : Parameters) (q : Chart) :
    DifferentiableAt ℝ (fun q : Chart => hX P (graphPoint P q)) q := by
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have hsub : DifferentiableAt ℝ (fun q : Chart => q 0 - P.EK) q :=
    d0.sub (differentiableAt_const P.EK)
  have t : DifferentiableAt ℝ (fun q : Chart => -P.GK * (q 0 - P.EK)) q :=
    hsub.const_mul (-P.GK)
  have e0 : ∀ q_ : Chart, (graphPoint P q_) 0 = q_ 0 := fun q_ => by simp [graphPoint]
  simp only [hX_eq, e0]
  exact t

private theorem hV_graph_diff (P : Parameters) (q : Chart)
    (hne : q 0 ≠ P.ECa) (hGCa : 0 < P.GCa) :
    DifferentiableAt ℝ (fun q : Chart => hV P (graphPoint P q)) q := by
  have hφ := criticalGraph_differentiableAt P q hne hGCa
  have d0 : DifferentiableAt ℝ (fun q : Chart => q 0) q := differentiableAt_apply 0 q
  have d1 : DifferentiableAt ℝ (fun q : Chart => q 1) q := differentiableAt_apply 1 q
  have dg : DifferentiableAt ℝ (fun q : Chart => gate P.VTd P.kd (q 0)) q :=
    gate_chart_diff P.VTd P.kd q
  have gd : DifferentiableAt ℝ (fun q : Chart => gateDeriv P.VTd P.kd (q 0)) q :=
    gateDeriv_chart_diff P.VTd P.kd q
  have hsub : DifferentiableAt ℝ (fun q : Chart => q 0 - P.ECa) q :=
    d0.sub (differentiableAt_const P.ECa)
  have inner1 : DifferentiableAt ℝ (fun q : Chart =>
      gateDeriv P.VTd P.kd (q 0) * (q 0 - P.ECa)) q := gd.mul hsub
  have inner : DifferentiableAt ℝ (fun q : Chart =>
      gateDeriv P.VTd P.kd (q 0) * (q 0 - P.ECa) + gate P.VTd P.kd (q 0)) q :=
    inner1.add dg
  have outer1 : DifferentiableAt ℝ
      (fun q : Chart => -P.GCa * criticalGraph P q) q := hφ.const_mul (-P.GCa)
  have outer : DifferentiableAt ℝ (fun q : Chart => -P.GCa * criticalGraph P q *
      (gateDeriv P.VTd P.kd (q 0) * (q 0 - P.ECa) + gate P.VTd P.kd (q 0))) q :=
    outer1.mul inner
  have k1 : DifferentiableAt ℝ (fun q : Chart => P.GK * q 1) q := d1.const_mul P.GK
  have full : DifferentiableAt ℝ (fun q : Chart => -P.GCa * criticalGraph P q *
      (gateDeriv P.VTd P.kd (q 0) * (q 0 - P.ECa) + gate P.VTd P.kd (q 0)) -
      P.GK * q 1) q := outer.sub k1
  have e0 : ∀ q_ : Chart, (graphPoint P q_) 0 = q_ 0 := fun q_ => by simp [graphPoint]
  have e1 : ∀ q_ : Chart, (graphPoint P q_) 1 = criticalGraph P q_ := fun q_ => by
    simp [graphPoint]
  have e2 : ∀ q_ : Chart, (graphPoint P q_) 2 = q_ 1 := fun q_ => by simp [graphPoint]
  simp only [hV_eq, e0, e1, e2]
  exact full

private theorem current_graphPoint (P : Parameters) (q : Chart)
    (hne : q 0 ≠ P.ECa) (hGCa : 0 < P.GCa) :
    current P (graphPoint P q) = 0 := by
  have hGCa' : P.GCa ≠ 0 := ne_of_gt hGCa
  have hd : gate P.VTd P.kd (q 0) ≠ 0 := gate_ne_zero _ _ _
  have hsub : q 0 - P.ECa ≠ 0 := sub_ne_zero.mpr hne
  have hden : P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGCa' hd) hsub
  have e0 : (graphPoint P q) 0 = q 0 := by simp [graphPoint]
  have e1 : (graphPoint P q) 1 = criticalGraph P q := by simp [graphPoint]
  have e2 : (graphPoint P q) 2 = q 1 := by simp [graphPoint]
  have hφ : criticalGraph P q * (P.GCa * gate P.VTd P.kd (q 0) * (q 0 - P.ECa))
      = -(P.GK * q 1 * (q 0 - P.EK)) := by
    simp only [criticalGraph]
    exact div_mul_cancel₀ _ hden
  simp only [current, e0, e1, e2]
  linear_combination -hφ

private theorem hF_graph_ne_zero (P : Parameters) (q : Chart)
    (hne : q 0 ≠ P.ECa) (hGCa : 0 < P.GCa) : hF P (graphPoint P q) ≠ 0 := by
  have hGCa' : P.GCa ≠ 0 := ne_of_gt hGCa
  have e0 : (graphPoint P q) 0 = q 0 := by simp [graphPoint]
  rw [hF_eq, e0]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hGCa') (gate_ne_zero _ _ _))
    (sub_ne_zero.mpr hne)

private theorem pathV_hasDerivAt (s : State) :
    HasDerivAt (fun V : ℝ => (![V, s 1, s 2] : State)) (Pi.single 0 1) (s 0) := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hclean : HasDerivAt (fun V : ℝ => V) (1 : ℝ) (s 0) := hasDerivAt_id' (s 0)
    have heq : (fun V : ℝ => (![V, s 1, s 2] : State) 0) =ᶠ[nhds (s 0)]
        (fun V : ℝ => V) :=
      Filter.Eventually.of_forall (fun V => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun _ : ℝ => s 1) (0 : ℝ) (s 0) :=
      hasDerivAt_const (s 0) (s 1)
    have heq : (fun V : ℝ => (![V, s 1, s 2] : State) 1) =ᶠ[nhds (s 0)]
        (fun _ : ℝ => s 1) :=
      Filter.Eventually.of_forall (fun V => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun _ : ℝ => s 2) (0 : ℝ) (s 0) :=
      hasDerivAt_const (s 0) (s 2)
    have heq : (fun V : ℝ => (![V, s 1, s 2] : State) 2) =ᶠ[nhds (s 0)]
        (fun _ : ℝ => s 2) :=
      Filter.Eventually.of_forall (fun V => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h

private theorem pathF_hasDerivAt (s : State) :
    HasDerivAt (fun f : ℝ => (![s 0, f, s 2] : State)) (Pi.single 1 1) (s 1) := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hclean : HasDerivAt (fun _ : ℝ => s 0) (0 : ℝ) (s 1) :=
      hasDerivAt_const (s 1) (s 0)
    have heq : (fun f : ℝ => (![s 0, f, s 2] : State) 0) =ᶠ[nhds (s 1)]
        (fun _ : ℝ => s 0) :=
      Filter.Eventually.of_forall (fun f => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun f : ℝ => f) (1 : ℝ) (s 1) := hasDerivAt_id' (s 1)
    have heq : (fun f : ℝ => (![s 0, f, s 2] : State) 1) =ᶠ[nhds (s 1)]
        (fun f : ℝ => f) :=
      Filter.Eventually.of_forall (fun f => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun _ : ℝ => s 2) (0 : ℝ) (s 1) :=
      hasDerivAt_const (s 1) (s 2)
    have heq : (fun f : ℝ => (![s 0, f, s 2] : State) 2) =ᶠ[nhds (s 1)]
        (fun _ : ℝ => s 2) :=
      Filter.Eventually.of_forall (fun f => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h

private theorem pathX_hasDerivAt (s : State) :
    HasDerivAt (fun x : ℝ => (![s 0, s 1, x] : State)) (Pi.single 2 1) (s 2) := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have hclean : HasDerivAt (fun _ : ℝ => s 0) (0 : ℝ) (s 2) :=
      hasDerivAt_const (s 2) (s 0)
    have heq : (fun x : ℝ => (![s 0, s 1, x] : State) 0) =ᶠ[nhds (s 2)]
        (fun _ : ℝ => s 0) :=
      Filter.Eventually.of_forall (fun x => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun _ : ℝ => s 1) (0 : ℝ) (s 2) :=
      hasDerivAt_const (s 2) (s 1)
    have heq : (fun x : ℝ => (![s 0, s 1, x] : State) 1) =ᶠ[nhds (s 2)]
        (fun _ : ℝ => s 1) :=
      Filter.Eventually.of_forall (fun x => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h
  · have hclean : HasDerivAt (fun x : ℝ => x) (1 : ℝ) (s 2) := hasDerivAt_id' (s 2)
    have heq : (fun x : ℝ => (![s 0, s 1, x] : State) 2) =ᶠ[nhds (s 2)]
        (fun x : ℝ => x) :=
      Filter.Eventually.of_forall (fun x => by simp)
    have h := hclean.congr_of_eventuallyEq heq
    simpa [Pi.single_apply] using h

private theorem hV_eq_fderiv (P : Parameters) (s : State) :
    hV P s = fderiv ℝ (current P) s (Pi.single 0 1) := by
  have hps : (![s 0, s 1, s 2] : State) = s := by
    funext i
    fin_cases i <;> simp
  have hH' : HasFDerivAt (current P) (fderiv ℝ (current P) s)
      ((fun V : ℝ => (![V, s 1, s 2] : State)) (s 0)) := by
    have hpt : ((fun V : ℝ => (![V, s 1, s 2] : State)) (s 0)) = s := hps
    rw [hpt]
    exact (current_differentiableAt P s).hasFDerivAt
  have hcomp : HasDerivAt (fun V => current P ![V, s 1, s 2])
      (fderiv ℝ (current P) s (Pi.single 0 1)) (s 0) :=
    HasFDerivAt.comp_hasDerivAt (s 0)
      (f := (fun V : ℝ => (![V, s 1, s 2] : State))) hH' (pathV_hasDerivAt s)
  have hd : deriv (fun V => current P ![V, s 1, s 2]) (s 0) =
      fderiv ℝ (current P) s (Pi.single 0 1) := hcomp.deriv
  simpa [hV] using hd

private theorem hF_eq_fderiv (P : Parameters) (s : State) :
    hF P s = fderiv ℝ (current P) s (Pi.single 1 1) := by
  have hps : (![s 0, s 1, s 2] : State) = s := by
    funext i
    fin_cases i <;> simp
  have hH' : HasFDerivAt (current P) (fderiv ℝ (current P) s)
      ((fun f : ℝ => (![s 0, f, s 2] : State)) (s 1)) := by
    have hpt : ((fun f : ℝ => (![s 0, f, s 2] : State)) (s 1)) = s := hps
    rw [hpt]
    exact (current_differentiableAt P s).hasFDerivAt
  have hcomp : HasDerivAt (fun f => current P ![s 0, f, s 2])
      (fderiv ℝ (current P) s (Pi.single 1 1)) (s 1) :=
    HasFDerivAt.comp_hasDerivAt (s 1)
      (f := (fun f : ℝ => (![s 0, f, s 2] : State))) hH' (pathF_hasDerivAt s)
  have hd : deriv (fun f => current P ![s 0, f, s 2]) (s 1) =
      fderiv ℝ (current P) s (Pi.single 1 1) := hcomp.deriv
  simpa [hF] using hd

private theorem hX_eq_fderiv (P : Parameters) (s : State) :
    hX P s = fderiv ℝ (current P) s (Pi.single 2 1) := by
  have hps : (![s 0, s 1, s 2] : State) = s := by
    funext i
    fin_cases i <;> simp
  have hH' : HasFDerivAt (current P) (fderiv ℝ (current P) s)
      ((fun x : ℝ => (![s 0, s 1, x] : State)) (s 2)) := by
    have hpt : ((fun x : ℝ => (![s 0, s 1, x] : State)) (s 2)) = s := hps
    rw [hpt]
    exact (current_differentiableAt P s).hasFDerivAt
  have hcomp : HasDerivAt (fun x => current P ![s 0, s 1, x])
      (fderiv ℝ (current P) s (Pi.single 2 1)) (s 2) :=
    HasFDerivAt.comp_hasDerivAt (s 2)
      (f := (fun x : ℝ => (![s 0, s 1, x] : State))) hH' (pathX_hasDerivAt s)
  have hd : deriv (fun x => current P ![s 0, s 1, x]) (s 2) =
      fderiv ℝ (current P) s (Pi.single 2 1) := hcomp.deriv
  simpa [hX] using hd

private theorem fderiv_current_expand (P : Parameters) (s w : State) :
    fderiv ℝ (current P) s w =
      hV P s * w 0 + hF P s * w 1 + hX P s * w 2 := by
  have hdecomp : w = w 0 • Pi.single (0 : Fin 3) 1 + w 1 • Pi.single (1 : Fin 3) 1 +
      w 2 • Pi.single (2 : Fin 3) 1 := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_smul, smul_eq_mul, ← hV_eq_fderiv P s, ← hF_eq_fderiv P s,
    ← hX_eq_fderiv P s]
  ring

private theorem graphComp_hasDerivAt (P : Parameters) (q : ℝ → Chart) (v : Chart) (t : ℝ)
    (hq : HasDerivAt q v t) (w1 : ℝ)
    (hφ : HasDerivAt (fun u => criticalGraph P (q u)) w1 t) :
    HasDerivAt (fun u => graphPoint P (q u)) ![v 0, w1, v 1] t := by
  have h0 := hasDerivAt_pi.1 hq 0
  have h1 := hasDerivAt_pi.1 hq 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have heq : (fun u => (graphPoint P (q u)) 0) =ᶠ[nhds t] (fun u => q u 0) :=
      Filter.Eventually.of_forall (fun u => by simp [graphPoint])
    have h := h0.congr_of_eventuallyEq heq
    simpa using h
  · have heq : (fun u => (graphPoint P (q u)) 1) =ᶠ[nhds t]
        (fun u => criticalGraph P (q u)) :=
      Filter.Eventually.of_forall (fun u => by simp [graphPoint])
    have h := hφ.congr_of_eventuallyEq heq
    simpa using h
  · have heq : (fun u => (graphPoint P (q u)) 2) =ᶠ[nhds t] (fun u => q u 1) :=
      Filter.Eventually.of_forall (fun u => by simp [graphPoint])
    have h := h1.congr_of_eventuallyEq heq
    simpa using h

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
public theorem folded_singularities (P : Parameters)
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
    := by
  have hCm' : P.Cm ≠ 0 := ne_of_gt hCm
  have hτf' : P.τf ≠ 0 := ne_of_gt hτf
  have hτx' : P.τx ≠ 0 := ne_of_gt hτx
  have hGCa' : P.GCa ≠ 0 := ne_of_gt hGCa
  -- The gate slopes need not be nonzero below: `gate` is differentiable for every
  -- `k`, since `x / 0 = 0` makes it constant at `k = 0`.
  have _ := hkd
  have _ := hkf
  have _ := hkx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) fast-time scaling
    intro s
    funext i
    fin_cases i
    · simp [fullField, fastField, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hCm']
    · simp [fullField, fastField, Pi.smul_apply, smul_eq_mul]
    · simp [fullField, fastField, Pi.smul_apply, smul_eq_mul]
  · -- (2) singular limit
    intro s
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [fastField, layerField]
    · have hcont : ContinuousAt (fun ε : ℝ => ε * slowF P s) (0 : ℝ) :=
        continuousAt_id.mul continuousAt_const
      simpa [fastField, layerField] using hcont.tendsto
    · have hcont : ContinuousAt (fun ε : ℝ => ε * slowX P s) (0 : ℝ) :=
        continuousAt_id.mul continuousAt_const
      simpa [fastField, layerField] using hcont.tendsto
  · -- (3) layer equilibria
    intro s
    constructor
    · simp [layerField, fastField]
    · simp [layerField, fastField, criticalManifold]
  · -- (4) graph chart
    intro V f x hVne
    have hd : gate P.VTd P.kd V ≠ 0 := gate_ne_zero _ _ _
    have hsub : V - P.ECa ≠ 0 := sub_ne_zero.mpr hVne
    have hden : P.GCa * gate P.VTd P.kd V * (V - P.ECa) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hGCa' hd) hsub
    have e0 : (![V, f, x] : State) 0 = V := by simp
    have e1 : (![V, f, x] : State) 1 = f := by simp
    have e2 : (![V, f, x] : State) 2 = x := by simp
    have g0 : (![V, x] : Chart) 0 = V := by simp
    have g1 : (![V, x] : Chart) 1 = x := by simp
    simp only [current, criticalGraph, e0, e1, e2, g0, g1]
    rw [eq_div_iff hden]
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  · -- (5) attracting / repelling / fold parts
    intro s
    simp [attractingPart, repellingPart, foldSet, criticalManifold]
  · -- (6) reduced equations
    intro q v t hne hq
    have h0 : HasDerivAt (fun u => q u 0) (v 0) t := hasDerivAt_pi.1 hq 0
    have hcont : ContinuousAt (fun u => q u 0) t := h0.continuousAt
    have hnbhd : ∀ᶠ u in nhds t, q u 0 ≠ P.ECa :=
      hcont.tendsto.eventually (eventually_ne_nhds hne)
    have hH0 : (fun u => current P (graphPoint P (q u))) =ᶠ[nhds t] (fun _ => 0) := by
      filter_upwards [hnbhd] with u hu
      exact current_graphPoint P (q u) hu hGCa
    have hHderiv : HasDerivAt (fun u => current P (graphPoint P (q u))) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hH0
    have key : ∀ w1 : ℝ, HasDerivAt (fun u => criticalGraph P (q u)) w1 t →
        hV P (graphPoint P (q t)) * v 0 + hF P (graphPoint P (q t)) * w1 +
          hX P (graphPoint P (q t)) * v 1 = 0 := by
      intro w1 hφw1
      have hS : HasDerivAt (fun u => graphPoint P (q u)) ![v 0, w1, v 1] t :=
        graphComp_hasDerivAt P q v t hq w1 hφw1
      have hH' : HasFDerivAt (current P) (fderiv ℝ (current P) (graphPoint P (q t)))
          ((fun u => graphPoint P (q u)) t) :=
        (current_differentiableAt P (graphPoint P (q t))).hasFDerivAt
      have hchain : HasDerivAt (fun u => current P (graphPoint P (q u)))
          (fderiv ℝ (current P) (graphPoint P (q t)) ![v 0, w1, v 1]) t :=
        HasFDerivAt.comp_hasDerivAt t (f := (fun u => graphPoint P (q u))) hH' hS
      have hzero : fderiv ℝ (current P) (graphPoint P (q t)) ![v 0, w1, v 1] = 0 :=
        HasDerivAt.unique hchain hHderiv
      have hexpand :=
        fderiv_current_expand P (graphPoint P (q t)) ![v 0, w1, v 1]
      have w0 : (![v 0, w1, v 1] : State) 0 = v 0 := by simp
      have w1e : (![v 0, w1, v 1] : State) 1 = w1 := by simp
      have w2 : (![v 0, w1, v 1] : State) 2 = v 1 := by simp
      rw [w0, w1e, w2] at hexpand
      rw [hzero] at hexpand
      exact hexpand.symm
    constructor
    · rintro ⟨hφg1, hv1⟩
      have hkey := key _ hφg1
      rw [hv1] at hkey
      refine ⟨?_, hv1⟩
      show -hV P (graphPoint P (q t)) * v 0 = numerator P (q t)
      have hnum : numerator P (q t) =
          hF P (graphPoint P (q t)) * slowF P (graphPoint P (q t)) +
          hX P (graphPoint P (q t)) * slowX P (graphPoint P (q t)) := rfl
      rw [hnum]
      linear_combination -hkey
    · rintro ⟨heq, hv1⟩
      have hφdiff : DifferentiableAt ℝ (fun u => criticalGraph P (q u)) t := by
        have h1 := criticalGraph_differentiableAt P (q t) hne hGCa
        have h2 := hq.differentiableAt
        have h := h1.comp t h2
        simpa [Function.comp_def] using h
      have hφw1 : HasDerivAt (fun u => criticalGraph P (q u))
          (deriv (fun u => criticalGraph P (q u)) t) t := hφdiff.hasDerivAt
      have hkey := key _ hφw1
      rw [hv1] at hkey
      have hFne := hF_graph_ne_zero P (q t) hne hGCa
      have heq' : -hV P (graphPoint P (q t)) * v 0 =
          hF P (graphPoint P (q t)) * slowF P (graphPoint P (q t)) +
          hX P (graphPoint P (q t)) * slowX P (graphPoint P (q t)) := heq
      have hmul : hF P (graphPoint P (q t)) *
          (deriv (fun u => criticalGraph P (q u)) t -
            slowF P (graphPoint P (q t))) = 0 := by
        linear_combination hkey + heq'
      have hsub : deriv (fun u => criticalGraph P (q u)) t -
          slowF P (graphPoint P (q t)) = 0 := by
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hFne
        · exact h
      have hderiv : deriv (fun u => criticalGraph P (q u)) t =
          slowF P (graphPoint P (q t)) := sub_eq_zero.mp hsub
      have hφg1 : HasDerivAt (fun u => criticalGraph P (q u))
          (slowF P (graphPoint P (q t))) t := by
        rw [← hderiv]
        exact hφw1
      exact ⟨hφg1, hv1⟩
  · -- (7) desingularized field
    intro q hne
    constructor
    · have hFg := hF_graph_diff P q
      have hXg := hX_graph_diff P q
      have hVg := hV_graph_diff P q hne hGCa
      have sFg := slowF_graph_diff P q hne hGCa
      have sXg := slowX_graph_diff P q
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · change DifferentiableAt ℝ (fun q_ : Chart => hF P (graphPoint P q_) *
            slowF P (graphPoint P q_) + hX P (graphPoint P q_) *
            slowX P (graphPoint P q_)) q
        exact (hFg.mul sFg).add (hXg.mul sXg)
      · change DifferentiableAt ℝ (fun q_ : Chart =>
            -hV P (graphPoint P q_) * slowX P (graphPoint P q_)) q
        exact (hVg.neg.mul sXg)
    · rfl
  · -- (8) ordinary and folded singularities
    intro q hne
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [IsOrdinary, hne]
    · simp [IsOrdinary, hne, fullField, div_eq_zero_iff, hCm']
    · intro hOrd
      obtain ⟨-, hh, hg1, hg2⟩ := hOrd
      simp [desingularizedField, numerator, hg1, hg2]
    · simp [IsFolded, hne]
    · intro hFold
      obtain ⟨-, hfold, hnum⟩ := hFold
      obtain ⟨hh, hhV, -⟩ := hfold
      simp [desingularizedField, hnum, hhV]
  · -- (9) node / saddle / focus
    intro q
    refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_, ?_, ?_⟩
    · -- node vs saddle: the constant term fixes the product
      rintro ⟨hN, hS⟩
      obtain ⟨-, l₁, l₂, hnode, hpos⟩ := hN
      obtain ⟨-, m₁, m₂, hsaddle, hneg⟩ := hS
      simp only [IsEigenvaluePair] at hnode hsaddle
      have heq : ((Polynomial.X - Polynomial.C (l₁ : ℂ)) *
          (Polynomial.X - Polynomial.C (l₂ : ℂ)))
          = ((Polynomial.X - Polynomial.C (m₁ : ℂ)) *
          (Polynomial.X - Polynomial.C (m₂ : ℂ))) := by
        rw [← hnode, ← hsaddle]
      have heval := congrArg (Polynomial.eval (0 : ℂ)) heq
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at heval
      have hcast : ((l₁ * l₂ : ℝ) : ℂ) = ((m₁ * m₂ : ℝ) : ℂ) := by
        push_cast
        linear_combination heval
      have hprod : l₁ * l₂ = m₁ * m₂ := Complex.ofReal_inj.mp hcast
      linarith
    · -- node vs focus: a focus eigenvalue cannot be real
      rintro ⟨hN, hF⟩
      obtain ⟨-, l₁, l₂, hnode, -⟩ := hN
      obtain ⟨-, z, hfocus, hne⟩ := hF
      simp only [IsEigenvaluePair] at hnode hfocus
      have heq : ((Polynomial.X - Polynomial.C (l₁ : ℂ)) *
          (Polynomial.X - Polynomial.C (l₂ : ℂ)))
          = ((Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (star z))) := by
        rw [← hnode, ← hfocus]
      have heval := congrArg (Polynomial.eval z) heq
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul] at heval
      rcases mul_eq_zero.mp heval with h | h
      · have hz : z = (l₁ : ℂ) := sub_eq_zero.mp h
        rw [hz, Complex.ofReal_im] at hne
        exact hne rfl
      · have hz : z = (l₂ : ℂ) := sub_eq_zero.mp h
        rw [hz, Complex.ofReal_im] at hne
        exact hne rfl
    · -- saddle vs focus: a focus eigenvalue cannot be real
      rintro ⟨hS, hF⟩
      obtain ⟨-, m₁, m₂, hsaddle, -⟩ := hS
      obtain ⟨-, z, hfocus, hne⟩ := hF
      simp only [IsEigenvaluePair] at hsaddle hfocus
      have heq : ((Polynomial.X - Polynomial.C (m₁ : ℂ)) *
          (Polynomial.X - Polynomial.C (m₂ : ℂ)))
          = ((Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (star z))) := by
        rw [← hsaddle, ← hfocus]
      have heval := congrArg (Polynomial.eval z) heq
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul] at heval
      rcases mul_eq_zero.mp heval with h | h
      · have hz : z = (m₁ : ℂ) := sub_eq_zero.mp h
        rw [hz, Complex.ofReal_im] at hne
        exact hne rfl
      · have hz : z = (m₂ : ℂ) := sub_eq_zero.mp h
        rw [hz, Complex.ofReal_im] at hne
        exact hne rfl

end WantedExt.Biology.FoldedSingularitiesWanted
