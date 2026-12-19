/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Algebra
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-!
# Coordinate connection, curvature identities, covariant derivatives along curves, and parallel
transport

For a smooth spacetime `S : Lorentzian.Spacetime I M` without boundary, this file builds the
differential-geometric toolkit needed for geodesics, variations, Jacobi fields, and Raychaudhuri
focusing:

## Main definitions and results

* `Lorentzian.Spacetime.coordFrame`, `Lorentzian.Spacetime.christoffel`: the coordinate frame
  vector fields `y ↦ (trivializationAt E (TangentSpace I) q).symmL ℝ y a` and the smooth symmetric
  Christoffel bilinear map `Γ_q : E → E →L[ℝ] E →L[ℝ] E` on `(extChartAt I q).target`.
* `Lorentzian.Spacetime.triv_connection_eq`: coordinate formula
  `(∇_v Y)_q = D(Y_q)(φ x) v_q + Γ_q(φ x)(v_q, Y_q(φ x))`.
* `Lorentzian.Spacetime.metricInCoord`, `Lorentzian.Spacetime.fderiv_metricInCoord`: coordinate
  metric `G_q(z)(u, w)` and its metric-compatibility derivative formula.
* `Lorentzian.Spacetime.curvInCoord`, `Lorentzian.Spacetime.triv_extendCurvature_eq_curvInCoord`:
  identification of `S.connection.extendCurvature` with the smooth coordinate curvature formula,
  together with the 4D null-frame Ricci trace identity `ricci_null_frame`
  (`Ric(k, k) = g(R(e₁, k) k, e₁) + g(R(e₂, k) k, e₂)`).
* `Lorentzian.Spacetime.HasCovDerivAlong`: weak metric-compatible covariant derivative `D_t V` along
  a curve `γ` on `s ⊆ ℝ`, proved unique and equivalent in charts to `V_q' + Γ_q(α)(α', V_q)`.
* `Lorentzian.Spacetime.coord_variation_symm`, `Lorentzian.Spacetime.coord_variation_comm`:
  symmetry `D_s α_t = D_t α_s` and curvature commutator `D_s D_t V - D_t D_s V = R(α_s, α_t) V`
  for smooth 2-parameter coordinate variations.
* `Lorentzian.Spacetime.exists_parallel_transport`, `Lorentzian.Spacetime.g_const_of_parallel`:
  global existence of parallel transport along any `C^∞` curve on a compact interval `[a, b]` and
  metric preservation along parallel vector fields.
-/

@[expose] public section

open Bundle FiberBundle VectorField Set Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Local coordinate frames, smooth bump extensions, and vanishing Lie brackets -/

/-- The coordinate frame vector field associated to `a : E` in the tangent trivialization at `q`. -/
def coordFrame (q : M) (a : E) (y : M) : TangentSpace I y :=
  (trivializationAt E (TangentSpace I) q).symmL ℝ y a

/-- The coordinate vector representation of a vector field `Y` in the chart at `q`. -/
def coordVec (q : M) (Y : (x : M) → TangentSpace I x) (z : E) : E :=
  let x := (extChartAt I q).symm z
  (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x (Y x)

omit [FiniteDimensional ℝ E] in
theorem contMDiffAt_coordFrame {q x : M} (a : E) (hx : x ∈ (chartAt H q).source) :
    CMDiffAt ∞ (T% (coordFrame (I := I) q a)) x := by
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  rw [(trivializationAt E (TangentSpace I) q).contMDiffAt_section_iff hxbase]
  refine (contMDiffAt_const (c := a)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) q).open_baseSet.mem_nhds hxbase] with y hy
  simp [coordFrame, Trivialization.symmL_apply _ hy, Trivialization.apply_mk_symm _ hy]

omit [FiniteDimensional ℝ E] in
theorem mdifferentiableAt_coordFrame {q x : M} (a : E) (hx : x ∈ (chartAt H q).source) :
    MDiffAt (T% (coordFrame (I := I) q a)) x :=
  (contMDiffAt_coordFrame a hx).mdifferentiableAt (by simp)

/-- Extending any locally smooth vector field near `x₀` to a global `C^∞` vector field agreeing
with it on a neighborhood of `x₀`. -/
theorem exists_global_contMDiff_eventuallyEq [T2Space M]
    {τ : (x : M) → TangentSpace I x} {U : Set M} {x₀ : M}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hτ : ∀ x ∈ U, CMDiffAt ∞ (T% τ) x) :
    ∃ s : (x : M) → TangentSpace I x, CMDiff ∞ (T% s) ∧ s =ᶠ[𝓝 x₀] τ := by
  obtain ⟨f, -, hfsub⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (hU.mem_nhds hx₀)
  refine ⟨fun x ↦ f x • τ x, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ tsupport f
    · exact f.contMDiffAt.smul_section (hτ x (hfsub hx))
    · have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hsec0 : (fun y ↦ TotalSpace.mk' E y (f y • τ y)) =ᶠ[𝓝 x]
          (fun y ↦ TotalSpace.mk' E y (0 : TangentSpace I y)) := by
        filter_upwards [hzero] with y hy
        exact TotalSpace.ext rfl (by simp [hy])
      have hzero_sec : CMDiff ∞ (T% (fun y : M ↦ (0 : TangentSpace I y))) :=
        contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
      exact (hzero_sec x).congr_of_eventuallyEq hsec0
  · filter_upwards [f.eventuallyEq_one] with y hy
    change f y • τ y = τ y
    have hy1 : f y = 1 := hy
    rw [hy1, one_smul]

omit [FiniteDimensional ℝ E] in
/-- For a chart `φ = extChartAt I q`, the pullback of the constant vector field `fun _ ↦ a` on `E`
agrees with `coordFrame q a` on `(chartAt H q).source`. -/
private lemma mpullback_extChartAt_const [I.Boundaryless] {q x : M} (a : E)
    (hx : x ∈ (chartAt H q).source) :
    mpullback I 𝓘(ℝ, E) (extChartAt I q) (fun z : E ↦ (a : TangentSpace 𝓘(ℝ, E) z)) x =
      coordFrame (I := I) q a x := by
  set φ := extChartAt I q
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  have hmf : mfderiv I 𝓘(ℝ, E) φ x =
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x := by
    have h1 := hasMFDerivAt_extChartAt (I := I) hx
    rw [h1.mfderiv]
    ext w
    rw [mfderiv_chartAt_eq_tangentCoordChange hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  let hcle := (trivializationAt E (TangentSpace I) q).continuousLinearEquivAt ℝ x hxbase
  have hinv_is : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible := by
    refine ⟨hcle, ?_⟩
    rw [hmf]
    ext w
    change ((trivializationAt E (TangentSpace I) q).continuousLinearEquivAt ℝ x hxbase) w =
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x w
    rw [Trivialization.coe_continuousLinearEquivAt_eq
      (trivializationAt E (TangentSpace I) q) hxbase]
  change (mfderiv I 𝓘(ℝ, E) φ x).inverse a = (trivializationAt E (TangentSpace I) q).symmL ℝ x a
  refine (hinv_is.inverse_apply_eq).mpr ?_
  rw [hmf, Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hxbase]
  change a = (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x
    ((trivializationAt E (TangentSpace I) q).symm x a)
  rw [(trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hxbase,
    (trivializationAt E (TangentSpace I) q).apply_mk_symm hxbase]

/-- Coordinate frame vector fields commute: `[coordFrame q a, coordFrame q b] = 0` everywhere on
`(chartAt H q).source`. -/
theorem mlieBracket_coordFrame [I.Boundaryless] {q x : M} (a b : E)
    (hx : x ∈ (chartAt H q).source) :
    mlieBracket I (coordFrame (I := I) q a) (coordFrame (I := I) q b) x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  set φ := extChartAt I q
  let Va : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun _ ↦ a
  let Vb : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun _ ↦ b
  have hVa : MDiffAt (T% Va) (φ x) :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (φ x)).mdifferentiableAt_section_iff 𝓘(ℝ, E) Va
      (FiberBundle.mem_baseSet_trivializationAt' _)).mpr
      (by simpa [Va] using mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)))
  have hVb : MDiffAt (T% Vb) (φ x) :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (φ x)).mdifferentiableAt_section_iff 𝓘(ℝ, E) Vb
      (FiberBundle.mem_baseSet_trivializationAt' _)).mpr
      (by simpa [Vb] using mdifferentiableAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)))
  have hφ : CMDiffAt ∞ φ x := contMDiffAt_extChartAt' hx
  have hpb := mpullback_mlieBracket (I := I) (I' := 𝓘(ℝ, E)) (n := ∞) hVa hVb hφ (by simp)
  have hzero_E : mlieBracket 𝓘(ℝ, E) Va Vb (φ x) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
    change fderiv ℝ (fun _ : E ↦ b) (φ x) a - fderiv ℝ (fun _ : E ↦ a) (φ x) b = 0
    simp
  have hEqA : mpullback I 𝓘(ℝ, E) φ Va =ᶠ[𝓝 x] coordFrame (I := I) q a := by
    filter_upwards [(chartAt H q).open_source.mem_nhds hx] with y hy
    exact mpullback_extChartAt_const a hy
  have hEqB : mpullback I 𝓘(ℝ, E) φ Vb =ᶠ[𝓝 x] coordFrame (I := I) q b := by
    filter_upwards [(chartAt H q).open_source.mem_nhds hx] with y hy
    exact mpullback_extChartAt_const b hy
  rw [← hEqA.mlieBracket_vectorField_eq hEqB, ← hpb]
  simp [mpullback_apply, hzero_E]

omit [FiniteDimensional ℝ E] in
/-- `FiberBundle.extend E v` agrees on `(chartAt H x).source` with `coordFrame x (triv x v)`. -/
theorem extend_eqOn_coordFrame {x : M} (v : TangentSpace I x) :
    EqOn (FiberBundle.extend (E := TangentSpace I) E v)
      (coordFrame (I := I) x ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v))
      (chartAt H x).source := by
  intro y hy
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hybase : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  dsimp only [FiberBundle.extend, coordFrame]
  rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) x) hybase,
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem ℝ hxbase]

/-! ### Christoffel bilinear map in coordinates -/

variable (S : Spacetime I M)

open Classical in
/-- **Christoffel bilinear map in an extended chart.** For `q : M` and `z ∈ (extChartAt I q).target`
with `x = (extChartAt I q).symm z`, `christoffel S q z a b` is the coordinate representation in `E`
of `∇_{E_a} E_b` at `x`. Outside the chart target it is `0`. -/
def christoffel (q : M) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  if hz : z ∈ (extChartAt I q).target then
    let x := (extChartAt I q).symm z
    let e := trivializationAt E (TangentSpace I) q
    have hx : x ∈ (chartAt H q).source := by
      simpa [x, extChartAt_source] using (extChartAt I q).map_target hz
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ LinearMap.toContinuousLinearMap
          { toFun := fun b ↦ e.continuousLinearMapAt ℝ x
              (S.connection (coordFrame (I := I) q b) x (e.symmL ℝ x a))
            map_add' := fun b₁ b₂ ↦ by
              have hEq : coordFrame (I := I) q (b₁ + b₂) =
                  coordFrame (I := I) q b₁ + coordFrame (I := I) q b₂ := by
                funext y; simp [coordFrame]
              rw [hEq, S.connection.isCovariantDerivativeOnUniv.add
                (mdifferentiableAt_coordFrame b₁ hx) (mdifferentiableAt_coordFrame b₂ hx)]
              simp
            map_smul' := fun r b ↦ by
              have hEq : coordFrame (I := I) q (r • b) =
                  (fun _ : M ↦ r) • coordFrame (I := I) q b := by
                funext y; simp [coordFrame]
              rw [hEq, S.connection.isCovariantDerivativeOnUniv.leibniz
                (mdifferentiableAt_coordFrame b hx) (mdifferentiableAt_const (c := r))]
              have h0 : mvfderiv I (fun _ : M ↦ r) x = 0 := by
                ext w
                simp [mvfderiv, mfderiv_const]
              simp [h0] }
        map_add' := fun a₁ a₂ ↦ by ext b; simp
        map_smul' := fun r a ↦ by ext b; simp }
  else 0

theorem christoffel_apply {q : M} {z : E} (hz : z ∈ (extChartAt I q).target) (a b : E) :
    S.christoffel q z a b =
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ ((extChartAt I q).symm z)
        (S.connection (coordFrame (I := I) q b) ((extChartAt I q).symm z)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z) a)) := by
  simp only [christoffel, hz, ↓reduceDIte]
  rfl

/-- **Symmetry of the Christoffel symbols** (`Γ_q(z)(a, b) = Γ_q(z)(b, a)`), from torsion-freeness
of the Levi-Civita connection and `[E_a, E_b] = 0`. -/
theorem christoffel_symm [I.Boundaryless] {q : M} {z : E} (a b : E) :
    S.christoffel q z a b = S.christoffel q z b a := by
  by_cases hz : z ∈ (extChartAt I q).target
  · set x := (extChartAt I q).symm z
    have hx : x ∈ (chartAt H q).source := by
      simpa [x, extChartAt_source] using (extChartAt I q).map_target hz
    rw [S.christoffel_apply hz, S.christoffel_apply hz]
    have htor := S.connection.torsion_apply
      (mdifferentiableAt_coordFrame a hx) (mdifferentiableAt_coordFrame b hx)
    rw [S.torsion_eq_zero x] at htor
    have hbr : mlieBracket I (coordFrame (I := I) q a) (coordFrame (I := I) q b) x = 0 :=
      mlieBracket_coordFrame a b hx
    rw [hbr, sub_zero] at htor
    have heq : S.connection (coordFrame (I := I) q b) x (coordFrame (I := I) q a x) =
        S.connection (coordFrame (I := I) q a) x (coordFrame (I := I) q b x) :=
      sub_eq_zero.mp htor.symm
    exact congrArg ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x) heq
  · simp only [christoffel, hz, ↓reduceDIte, zero_apply]

/-- **Smoothness of Christoffel symbols.** On `(extChartAt I q).target`, `z ↦ S.christoffel q z`
is `C^∞`. -/
theorem contDiffOn_christoffel [T2Space M] [I.Boundaryless] (q : M) :
    ContDiffOn ℝ ∞ (S.christoffel q) (extChartAt I q).target := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b z₀ hz₀
  have hopen : IsOpen φ.target := isOpen_extChartAt_target q
  refine ContDiffAt.contDiffWithinAt ?_
  set x₀ := φ.symm z₀
  have hx₀ : x₀ ∈ (chartAt H q).source := by
    simpa [φ, x₀, extChartAt_source] using φ.map_target hz₀
  obtain ⟨Xa, hXa, hXa_eq⟩ := exists_global_contMDiff_eventuallyEq (I := I)
    (chartAt H q).open_source hx₀ (fun y hy ↦ contMDiffAt_coordFrame a hy)
  obtain ⟨Xb, hXb, hXb_eq⟩ := exists_global_contMDiff_eventuallyEq (I := I)
    (chartAt H q).open_source hx₀ (fun y hy ↦ contMDiffAt_coordFrame b hy)
  have hconn_sm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (S.connection Xb x)) := by
    rw [← contMDiffOn_univ]
    have hinst : ContMDiffCovariantDerivativeOn (I := I) E ∞ S.connection.toFun univ :=
      S.connection_contMDiff.contMDiff
    have hXb_on : ContMDiffOn I I.tangent (∞ + 1) (T% Xb) univ := by
      simpa using hXb.contMDiffOn
    exact hinst.contMDiff hXb_on
  have hsec_sm : CMDiff ∞ (T% (fun x ↦ S.connection Xb x (Xa x))) := fun x ↦
    (hconn_sm x).clm_bundle_apply (F₁ := E) (hXa x)
  have htriv_sm : CMDiffAt ∞ (fun x ↦ (e ⟨x, S.connection Xb x (Xa x)⟩).2) x₀ :=
    (e.contMDiffAt_section_iff (by simpa [e, TangentBundle.trivializationAt_baseSet] using hx₀)).mp
      (hsec_sm x₀)
  have hsymm_sm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z₀ :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).contMDiffAt (hopen.mem_nhds hz₀)
  have hcomp_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      ((fun x ↦ (e ⟨x, S.connection Xb x (Xa x)⟩).2) ∘ φ.symm) z₀ :=
    htriv_sm.comp z₀ hsymm_sm
  have hcomp_sm : ContDiffAt ℝ ∞
      (fun z ↦ (e ⟨φ.symm z, S.connection Xb (φ.symm z) (Xa (φ.symm z))⟩).2) z₀ :=
    contMDiffAt_iff_contDiffAt.mp hcomp_m
  refine hcomp_sm.congr_of_eventuallyEq ?_
  have hsymm_cont : ContinuousAt φ.symm z₀ := hsymm_sm.continuousAt
  filter_upwards [hopen.mem_nhds hz₀,
    hsymm_cont.eventually (hXa_eq.and hXb_eq.eventuallyEq_nhds)] with z hz ⟨hza, hzb⟩
  have hzsrc : φ.symm z ∈ (chartAt H q).source := by
    simpa [φ, extChartAt_source] using φ.map_target hz
  have hzbase : φ.symm z ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hzsrc
  rw [S.christoffel_apply hz, e.continuousLinearMapAt_apply_of_mem ℝ hzbase]
  have hcongr : S.connection (coordFrame (I := I) q b) (φ.symm z) =
      S.connection Xb (φ.symm z) :=
    S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_coordFrame b hzsrc) ((hXb (φ.symm z)).mdifferentiableAt (by simp))
      univ_mem hzb.symm
  rw [hcongr]
  have hza' : Xa (φ.symm z) = e.symmL ℝ (φ.symm z) a := hza
  rw [hza']

/-- **Coordinate formula for the covariant derivative `∇_v Y`.** For any vector field `Y`
differentiable at `x ∈ (chartAt H q).source` and any `v ∈ T_x M`, the coordinate vector of
`∇_v Y` in the chart at `q` equals `D(coordVec q Y)(φ x)(triv v) + Γ_q(φ x)(triv v, triv (Y x))`. -/
theorem triv_connection_eq [I.Boundaryless] {q x : M} (hx : x ∈ (chartAt H q).source)
    {Y : (y : M) → TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x (S.connection Y x v) =
      fderiv ℝ (coordVec (I := I) q Y) (extChartAt I q x)
          ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x v) +
        S.christoffel q (extChartAt I q x)
          ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x v)
          ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ x (Y x)) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  have hxbase : x ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have hφx : φ x ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hx)
  set vq : E := e.continuousLinearMapAt ℝ x v
  have hv_eq : v = e.symmL ℝ x vq := by
    dsimp [vq]
    rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    exact (e.symm_apply_apply_mk hxbase v).symm
  -- Express `Y` near `x` in a finite basis `b` of `E`.
  let b := Module.finBasis ℝ E
  let Yc : M → E := fun y ↦ (e ⟨y, Y y⟩).2
  have hYc_md : MDiffAt Yc x := (e.mdifferentiableAt_section_iff I Y hxbase).mp hY
  have hYq_diff : DifferentiableAt ℝ (coordVec (I := I) q Y) (φ x) := by
    have hsymm : MDiffAt φ.symm (φ x) :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hφx)).mdifferentiableAt one_ne_zero
    have h1 : MDiffAt (Yc ∘ φ.symm) (φ x) := by
      have h' : MDiffAt Yc (φ.symm (φ x)) := by
        rwa [φ.left_inv (by simpa [φ, extChartAt_source] using hx)]
      exact h'.comp (φ x) hsymm
    have heq : coordVec (I := I) q Y =ᶠ[𝓝 (φ x)] Yc ∘ φ.symm := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hφx] with z hz
      have hzbase : φ.symm z ∈ e.baseSet := by
        simpa [φ, e, TangentBundle.trivializationAt_baseSet,
          extChartAt_source] using φ.map_target hz
      simp only [coordVec, Yc, Function.comp_apply]
      exact e.continuousLinearMapAt_apply_of_mem ℝ hzbase _
    exact (mdifferentiableAt_iff_differentiableAt.mp h1).congr_of_eventuallyEq heq
  let compFn (i : Fin (Module.finrank ℝ E)) (y : M) : ℝ := b.repr (Yc y) i
  have hcomp_md (i : Fin (Module.finrank ℝ E)) : MDiffAt (compFn i) x := by
    have hL : MDiffAt (LinearMap.toContinuousLinearMap (b.coord i)) (Yc x) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.mdifferentiableAt
    exact hL.comp x hYc_md
  -- On `e.baseSet`, `Y y = ∑ i, compFn i y • coordFrame q (b i) y`.
  have hY_sum : Y =ᶠ[𝓝 x] fun y ↦ ∑ i, compFn i y • coordFrame (I := I) q (b i) y := by
    filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
    have h1 : Y y = e.symmL ℝ y (Yc y) := by
      rw [Trivialization.symmL_apply e hy]
      exact (e.symm_apply_apply_mk hy (Y y)).symm
    rw [h1]
    conv_lhs => rw [← b.sum_repr (Yc y)]
    simp only [map_sum, map_smul, coordFrame, compFn]
    rfl
  -- For any `s : Finset`, the partial sum `y ↦ ∑ j ∈ s, compFn j y • coordFrame q (b j) y` is
  -- differentiable at `x` (in the trivialization `e`, it is simply `y ↦ ∑ j ∈ s, compFn j y • b
  -- j`).
  have hsum_md (s : Finset (Fin (Module.finrank ℝ E))) :
      MDiffAt (T% (fun y ↦ ∑ j ∈ s, compFn j y • coordFrame (I := I) q (b j) y)) x := by
    rw [e.mdifferentiableAt_section_iff I _ hxbase]
    have hE_md : MDiffAt (fun y ↦ ∑ j ∈ s, compFn j y • b j) x := by
      induction s using Finset.induction_on with
      | empty => simpa using mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, E))
      | insert j t hjt iht =>
        have h1 : MDiffAt (fun y ↦ compFn j y • b j) x :=
          (hcomp_md j).smul (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, E)))
        have hadd := h1.add iht
        refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        simp [Finset.sum_insert hjt]
    refine hE_md.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    simp only [map_sum, map_smul, coordFrame]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [e] at hy ⊢
    rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hy,
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hy,
      (trivializationAt E (TangentSpace I) q).apply_mk_symm hy]
  have hconn_eq : S.connection Y x =
      S.connection (fun y ↦ ∑ i, compFn i y • coordFrame (I := I) q (b i) y) x :=
    S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY (hsum_md Finset.univ)
      univ_mem hY_sum
  have hsum_rule : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      S.connection (fun y ↦ ∑ i ∈ s, compFn i y • coordFrame (I := I) q (b i) y) x =
        ∑ i ∈ s, (compFn i x • S.connection (coordFrame (I := I) q (b i)) x +
          (mvfderiv I (compFn i) x).smulRight (coordFrame (I := I) q (b i) x)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact congrFun S.connection.zero x
    | insert i s hi ih =>
      have hterm_md : MDiffAt (T% (fun y ↦ compFn i y • coordFrame (I := I) q (b i) y)) x :=
        (hcomp_md i).smul_section (mdifferentiableAt_coordFrame (b i) hx)
      have hsplit : (fun y ↦ ∑ j ∈ insert i s, compFn j y • coordFrame (I := I) q (b j) y) =
          (fun y ↦ compFn i y • coordFrame (I := I) q (b i) y) +
            (fun y ↦ ∑ j ∈ s, compFn j y • coordFrame (I := I) q (b j) y) := by
        funext y; simp [Finset.sum_insert hi]
      rw [hsplit, S.connection.isCovariantDerivativeOnUniv.add hterm_md (hsum_md s), ih,
        Finset.sum_insert hi]
      congr 1
      exact S.connection.isCovariantDerivativeOnUniv.leibniz
        (mdifferentiableAt_coordFrame (b i) hx) (hcomp_md i)
  rw [hconn_eq, hsum_rule Finset.univ]
  simp only [sum_apply, add_apply, smul_apply, smulRight_apply, map_sum, map_add, map_smul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · have hterm : ∀ i,
        (mvfderiv I (compFn i) x v) • e.continuousLinearMapAt ℝ x (coordFrame (I := I) q (b i) x) =
        b.repr (fderiv ℝ (coordVec (I := I) q Y) (φ x) vq) i • b i := by
      intro i
      have hframe_id : e.continuousLinearMapAt ℝ x (coordFrame (I := I) q (b i) x) = b i := by
        dsimp only [coordFrame, e]
        rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) q) hxbase,
          (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hxbase,
          (trivializationAt E (TangentSpace I) q).apply_mk_symm hxbase]
      rw [hframe_id]
      congr 1
      have hcomp_eq : compFn i =ᶠ[𝓝 x] (fun z ↦ b.repr (coordVec (I := I) q Y z) i) ∘ φ := by
        filter_upwards [(chartAt H q).open_source.mem_nhds hx] with y hy
        have hybase : y ∈ (trivializationAt E (TangentSpace I) q).baseSet := by
          simpa [TangentBundle.trivializationAt_baseSet] using hy
        have hinv : (extChartAt I q).symm (extChartAt I q y) = y :=
          (extChartAt I q).left_inv (by simpa [extChartAt_source] using hy)
        change b.repr (e ⟨y, Y y⟩).2 i =
          b.repr ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
            ((extChartAt I q).symm (extChartAt I q y))
            (Y ((extChartAt I q).symm (extChartAt I q y)))) i
        rw [hinv,
          (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem ℝ hybase]
      have hφ_mf : HasMFDerivAt I 𝓘(ℝ, E) φ x (e.continuousLinearMapAt ℝ x) := by
        refine (hasMFDerivAt_extChartAt (I := I) hx).congr_mfderiv ?_
        ext w
        rw [mfderiv_chartAt_eq_tangentCoordChange hx,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
      have hlin : HasFDerivAt (fun z ↦ b.repr (coordVec (I := I) q Y z) i)
          ((LinearMap.toContinuousLinearMap (b.coord i)).comp
            (fderiv ℝ (coordVec (I := I) q Y) (φ x))) (φ x) :=
        (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp (φ x)
          hYq_diff.hasFDerivAt
      have hchain := (hasMFDerivAt_iff_hasFDerivAt.mpr hlin).comp x hφ_mf
      have hmf := (hchain.congr_of_eventuallyEq hcomp_eq).mfderiv
      change (NormedSpace.fromTangentSpace _) (mfderiv I 𝓘(ℝ, ℝ) (compFn i) x v) = _
      rw [hmf]
      rfl
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    exact b.sum_repr (fderiv ℝ (coordVec (I := I) q Y) (φ x) vq)
  · have hYc_eq : Yc x = e.continuousLinearMapAt ℝ x (Y x) := by
      dsimp only [Yc]
      rw [e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    have hterm : ∀ i, compFn i x •
        e.continuousLinearMapAt ℝ x (S.connection (coordFrame (I := I) q (b i)) x v) =
        compFn i x • S.christoffel q (φ x) vq (b i) := by
      intro i
      rw [S.christoffel_apply hφx, φ.left_inv (by simpa [φ, extChartAt_source] using hx), ← hv_eq]
    refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
    have hsum_sm : ∑ i, compFn i x • S.christoffel q (φ x) vq (b i) =
        S.christoffel q (φ x) vq (∑ i, compFn i x • b i) := by
      simp only [map_sum, map_smul]
    rw [hsum_sm]
    congr 1
    rw [← hYc_eq]
    exact b.sum_repr (Yc x)

/-! ### Metric in coordinates and metric compatibility -/

/-- The Lorentzian metric `S.g` expressed in the chart `extChartAt I q`:
`metricInCoord S q z u w = g_{φ⁻¹(z)}(E_u, E_w)`. -/
def metricInCoord (q : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let x := (extChartAt I q).symm z
  let e := trivializationAt E (TangentSpace I) q
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ S.g x (e.symmL ℝ x u) (e.symmL ℝ x w)
          map_add' := fun w₁ w₂ ↦ by simp
          map_smul' := fun r w ↦ by simp }
      map_add' := fun u₁ u₂ ↦ by ext w; simp
      map_smul' := fun r u ↦ by ext w; simp }

@[simp]
theorem metricInCoord_apply (q : M) (z u w : E) :
    S.metricInCoord q z u w =
      S.g ((extChartAt I q).symm z)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z) u)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm z) w) := rfl

theorem metricInCoord_symm (q : M) (z u w : E) :
    S.metricInCoord q z u w = S.metricInCoord q z w u :=
  S.symm _ _ _

theorem contDiffOn_metricInCoord [I.Boundaryless] (q : M) :
    ContDiffOn ℝ ∞ (S.metricInCoord q) (extChartAt I q).target := by
  set φ := extChartAt I q
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro w z hz
  have hx : φ.symm z ∈ (chartAt H q).source := by
    simpa [φ, extChartAt_source] using φ.map_target hz
  have h1 := S.contMDiffAt_g_apply (contMDiffAt_coordFrame u hx) (contMDiffAt_coordFrame w hx)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hz)
  exact (contMDiffAt_iff_contDiffAt.mp (h1.comp z hsymm)).contDiffWithinAt

/-- Nondegeneracy of `metricInCoord S q z` for `z ∈ (extChartAt I q).target`. -/
theorem metricInCoord_nondegenerate {q : M} {z : E} (hz : z ∈ (extChartAt I q).target)
    {u : E} (hu : ∀ w : E, S.metricInCoord q z u w = 0) : u = 0 := by
  set x := (extChartAt I q).symm z
  set e := trivializationAt E (TangentSpace I) q
  have hx : x ∈ (chartAt H q).source := by
    simpa [x, extChartAt_source] using (extChartAt I q).map_target hz
  have hxbase : x ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have h0 : e.symmL ℝ x u = 0 := by
    apply S.nondegenerate x
    intro v
    have hv : v = e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) := by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact (e.symm_apply_apply_mk hxbase v).symm
    rw [hv]
    exact hu (e.continuousLinearMapAt ℝ x v)
  have h1 := congrArg (e.continuousLinearMapAt ℝ x) h0
  simp only [map_zero] at h1
  rwa [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase,
    e.apply_mk_symm hxbase] at h1

/-- **Metric compatibility in coordinates.** For `z ∈ (extChartAt I q).target` and `a, u, w : E`,
`D_a (G_q(·)(u, w))(z) = G_q(z)(Γ_q(z)(a, u), w) + G_q(z)(u, Γ_q(z)(a, w))`. -/
theorem fderiv_metricInCoord [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) (a u w : E) :
    fderiv ℝ (fun z' ↦ S.metricInCoord q z' u w) z a =
      S.metricInCoord q z (S.christoffel q z a u) w +
        S.metricInCoord q z u (S.christoffel q z a w) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set x := φ.symm z
  have hx : x ∈ (chartAt H q).source := by
    simpa [φ, x, extChartAt_source] using φ.map_target hz
  have hxbase : x ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hx
  have hmc := S.metric_compatible (coordFrame (I := I) q u) (coordFrame (I := I) q w) x
    (mdifferentiableAt_coordFrame u hx) (mdifferentiableAt_coordFrame w hx) (e.symmL ℝ x a)
  -- Relate `mfderiv I 𝓘(ℝ) (fun y ↦ g y (E_u y) (E_w y)) x (e.symmL ℝ x a)` to `fderiv ℝ (G_q · u
  -- w) z a`.
  have hsymm_mf : HasMFDerivAt 𝓘(ℝ, E) I φ.symm z (e.symmL ℝ x) := by
    have hmd : MDiffAt φ.symm z :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt one_ne_zero
    refine hmd.hasMFDerivAt.congr_mfderiv ?_
    have hcomp_id := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hz
    rw [I.range_eq_univ, mfderivWithin_univ] at hcomp_id
    have hφ_eq : mfderiv I 𝓘(ℝ, E) φ x = e.continuousLinearMapAt ℝ x := by
      rw [(hasMFDerivAt_extChartAt (I := I) hx).mfderiv]
      ext v
      rw [mfderiv_chartAt_eq_tangentCoordChange hx,
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
    ext v
    have hL : e.continuousLinearMapAt ℝ x ((mfderiv 𝓘(ℝ, E) I φ.symm z) v) = v := by
      rw [← hφ_eq]
      exact congrArg (fun f ↦ f v) hcomp_id
    have hinv : ∀ ξ : TangentSpace I x, e.symmL ℝ x (e.continuousLinearMapAt ℝ x ξ) = ξ :=
      fun ξ ↦ by
      rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
      exact e.symm_apply_apply_mk hxbase ξ
    exact (hinv _).symm.trans (congrArg (e.symmL ℝ x) hL)
  have hg_md : MDiffAt (fun y ↦ S.g y (coordFrame (I := I) q u y) (coordFrame (I := I) q w y)) x :=
    (S.contMDiffAt_g_apply (contMDiffAt_coordFrame u hx)
      (contMDiffAt_coordFrame w hx)).mdifferentiableAt
      (by simp)
  have hcomp := hg_md.hasMFDerivAt.comp z hsymm_mf
  have hfd : HasFDerivAt (fun z' ↦ S.metricInCoord q z' u w)
      (mvfderiv I (fun y ↦ S.g y (coordFrame (I := I) q u y) (coordFrame (I := I) q w y)) x ∘L
        e.symmL ℝ x) z :=
    hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  have hmc' : mvfderiv I (fun y ↦ S.g y (coordFrame (I := I) q u y) (coordFrame (I := I) q w y)) x
      (e.symmL ℝ x a) =
      S.g x (S.connection (coordFrame (I := I) q u) x (e.symmL ℝ x a)) (coordFrame (I := I) q w x) +
        S.g x (coordFrame (I :=
          I) q u x) (S.connection (coordFrame (I := I) q w) x (e.symmL ℝ x a)) :=
    hmc
  rw [hmc', S.christoffel_apply hz, S.christoffel_apply hz]
  have hinv : ∀ ξ : TangentSpace I x, e.symmL ℝ x (e.continuousLinearMapAt ℝ x ξ) = ξ := fun ξ ↦ by
    rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    exact e.symm_apply_apply_mk hxbase ξ
  change S.g x (S.connection (coordFrame (I := I) q u) x (e.symmL ℝ x a)) (e.symmL ℝ x w) +
      S.g x (e.symmL ℝ x u) (S.connection (coordFrame (I := I) q w) x (e.symmL ℝ x a)) =
    S.g x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x
        (S.connection (coordFrame (I := I) q u) x (e.symmL ℝ x a)))) (e.symmL ℝ x w) +
      S.g x (e.symmL ℝ x u) (e.symmL ℝ x (e.continuousLinearMapAt ℝ x
        (S.connection (coordFrame (I := I) q w) x (e.symmL ℝ x a))))
  rw [hinv, hinv]

/-! ### Coordinate curvature formula and full Riemann / Ricci tensor identities -/

/-- **Curvature in coordinates.** For `q : M`, `z : E`, and `u, v, w : E`:
`R_q(z)(u, v) w = D_u(Γ_q(·)(v, w))(z) - D_v(Γ_q(·)(u, w))(z) + Γ_q(z)(u, Γ_q(z)(v, w)) - Γ_q(z)(v,
Γ_q(z)(u, w))`. -/
def curvInCoord (q : M) (z u v w : E) : E :=
  fderiv ℝ (fun z' ↦ S.christoffel q z' v w) z u -
    fderiv ℝ (fun z' ↦ S.christoffel q z' u w) z v +
    S.christoffel q z u (S.christoffel q z v w) -
    S.christoffel q z v (S.christoffel q z u w)

/-- **Identification of `S.connection.extendCurvature` with `curvInCoord`.** -/
theorem triv_extendCurvature_eq_curvInCoord [T2Space M] [I.Boundaryless] (x : M)
    (u v w : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x
        (S.connection.extendCurvature x u v w) =
      S.curvInCoord x (extChartAt I x x)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x u)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v)
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w) := by
  set φ := extChartAt I x
  set e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hφx : φ x ∈ φ.target := mem_extChartAt_target x
  set uq : E := e.continuousLinearMapAt ℝ x u
  set vq : E := e.continuousLinearMapAt ℝ x v
  set wq : E := e.continuousLinearMapAt ℝ x w
  have hEu : FiberBundle.extend (E := TangentSpace I) E u =ᶠ[𝓝 x] coordFrame (I := I) x uq :=
    (extend_eqOn_coordFrame u).eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hx)
  have hEv : FiberBundle.extend (E := TangentSpace I) E v =ᶠ[𝓝 x] coordFrame (I := I) x vq :=
    (extend_eqOn_coordFrame v).eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hx)
  have hEw : FiberBundle.extend (E := TangentSpace I) E w =ᶠ[𝓝 x] coordFrame (I := I) x wq :=
    (extend_eqOn_coordFrame w).eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hx)
  have hnabla_term : ∀ (a b : E),
      e.continuousLinearMapAt ℝ x (S.connection (fun y ↦
        S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
          (coordFrame (I := I) x b y)) x (e.symmL ℝ x a)) =
        fderiv ℝ (fun z' ↦ S.christoffel x z' b wq) (φ x) a +
          S.christoffel x (φ x) a (S.christoffel x (φ x) b wq) := by
    intro a b
    set Z : (y : M) → TangentSpace I y := fun y ↦
      S.connection (FiberBundle.extend (E := TangentSpace I) E w) y (coordFrame (I := I) x b y)
    have hZ_eq : ∀ᶠ y in 𝓝 x, Z y = e.symmL ℝ y (S.christoffel x (φ y) b wq) := by
      filter_upwards [(chartAt H x).open_source.mem_nhds hx, hEw.eventuallyEq_nhds] with y hy hyw
      have hybase : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
      have hyφ : φ y ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hy)
      have hcongr : S.connection (FiberBundle.extend (E := TangentSpace I) E w) y =
          S.connection (coordFrame (I := I) x wq) y :=
        S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((mdifferentiableAt_coordFrame wq hy).congr_of_eventuallyEq
            (by filter_upwards [hyw] with r hr; exact TotalSpace.ext rfl (heq_of_eq hr)))
          (mdifferentiableAt_coordFrame wq hy) univ_mem hyw
      have h1 : S.christoffel x (φ y) b wq = e.continuousLinearMapAt ℝ y (Z y) := by
        rw [S.christoffel_apply hyφ]
        dsimp only [Z, coordFrame]
        rw [φ.left_inv (by simpa [φ, extChartAt_source] using hy), hcongr]
      rw [h1, Trivialization.symmL_apply e hybase, e.continuousLinearMapAt_apply_of_mem ℝ hybase]
      exact (e.symm_apply_apply_mk hybase (Z y)).symm
    have hZ_sm : CMDiffAt ∞ (T% Z) x := by
      have hΓ_sm : CMDiffAt ∞ (fun y ↦ S.christoffel x (φ y) b wq) x := by
        have h1 : ContDiffAt ℝ ∞ (fun z ↦ S.christoffel x z b wq) (φ x) :=
          (((S.contDiffOn_christoffel x).clm_apply (contDiffOn_const (c := b))).clm_apply
            (contDiffOn_const (c := wq))).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hφx)
        exact h1.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
      have hsec : CMDiffAt ∞ (T% (fun y ↦ e.symmL ℝ y (S.christoffel x (φ y) b wq))) x := by
        rw [e.contMDiffAt_section_iff hxbase]
        refine hΓ_sm.congr_of_eventuallyEq ?_
        filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
        simp [Trivialization.symmL_apply e hy, e.apply_mk_symm hy]
      refine hsec.congr_of_eventuallyEq ?_
      filter_upwards [hZ_eq] with y hy
      exact TotalSpace.ext rfl (heq_of_eq hy)
    have hZ_md : MDiffAt (T% Z) x := hZ_sm.mdifferentiableAt (by simp)
    rw [S.triv_connection_eq hx hZ_md (e.symmL ℝ x a)]
    have ha_id : e.continuousLinearMapAt ℝ x (e.symmL ℝ x a) = a := by
      dsimp only [e]
      rw [Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) x) hxbase,
        (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem ℝ hxbase,
        (trivializationAt E (TangentSpace I) x).apply_mk_symm hxbase]
    rw [ha_id]
    have hcoordZ : coordVec (I := I) x Z =ᶠ[𝓝 (φ x)] fun z' ↦ S.christoffel x z' b wq := by
      have hsymm_cont : ContinuousAt φ.symm (φ x) :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds hφx)).continuousAt
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds hφx,
        hsymm_cont.eventually (by rwa [extChartAt_to_inv x] : ∀ᶠ y in 𝓝 (φ.symm (φ x)),
          Z y = e.symmL ℝ y (S.christoffel x (φ y) b wq))] with z hz hzy
      have hzsrc : φ.symm z ∈ (chartAt H x).source := by
        simpa [φ, extChartAt_source] using φ.map_target hz
      have hzbase : φ.symm z ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hzsrc
      change (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ (φ.symm z)
        (Z (φ.symm z)) = _
      rw [hzy, φ.right_inv hz,
        Trivialization.symmL_apply (R := ℝ) (trivializationAt E (TangentSpace I) x) hzbase,
        (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem ℝ hzbase,
        (trivializationAt E (TangentSpace I) x).apply_mk_symm hzbase]
    have hZx : e.continuousLinearMapAt ℝ x (Z x) = S.christoffel x (φ x) b wq := by
      have h0 : coordVec (I := I) x Z (φ x) = S.christoffel x (φ x) b wq := hcoordZ.eq_of_nhds
      change (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ
        ((extChartAt I x).symm (extChartAt I x x))
        (Z ((extChartAt I x).symm (extChartAt I x x))) = _ at h0
      rw [extChartAt_to_inv x] at h0
      exact h0
    rw [hcoordZ.fderiv_eq, hZx]
  have hZ_md_of : ∀ (b : E), MDiffAt (T% (fun y ↦
      S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (coordFrame (I := I) x b y))) x := by
    intro b
    set Z : (y : M) → TangentSpace I y := fun y ↦
      S.connection (FiberBundle.extend (E := TangentSpace I) E w) y (coordFrame (I := I) x b y)
    have hZ_eq : ∀ᶠ y in 𝓝 x, Z y = e.symmL ℝ y (S.christoffel x (φ y) b wq) := by
      filter_upwards [(chartAt H x).open_source.mem_nhds hx, hEw.eventuallyEq_nhds] with y hy hyw
      have hybase : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
      have hyφ : φ y ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hy)
      have hcongr : S.connection (FiberBundle.extend (E := TangentSpace I) E w) y =
          S.connection (coordFrame (I := I) x wq) y :=
        S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((mdifferentiableAt_coordFrame wq hy).congr_of_eventuallyEq
            (by filter_upwards [hyw] with r hr; exact TotalSpace.ext rfl (heq_of_eq hr)))
          (mdifferentiableAt_coordFrame wq hy) univ_mem hyw
      have h1 : S.christoffel x (φ y) b wq = e.continuousLinearMapAt ℝ y (Z y) := by
        rw [S.christoffel_apply hyφ]
        dsimp only [Z, coordFrame]
        rw [φ.left_inv (by simpa [φ, extChartAt_source] using hy), hcongr]
      rw [h1, Trivialization.symmL_apply e hybase, e.continuousLinearMapAt_apply_of_mem ℝ hybase]
      exact (e.symm_apply_apply_mk hybase (Z y)).symm
    have hΓ_sm : CMDiffAt ∞ (fun y ↦ S.christoffel x (φ y) b wq) x := by
      have h1 : ContDiffAt ℝ ∞ (fun z ↦ S.christoffel x z b wq) (φ x) :=
        (((S.contDiffOn_christoffel x).clm_apply (contDiffOn_const (c := b))).clm_apply
          (contDiffOn_const (c := wq))).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hφx)
      exact h1.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
    have hsec : CMDiffAt ∞ (T% (fun y ↦ e.symmL ℝ y (S.christoffel x (φ y) b wq))) x := by
      rw [e.contMDiffAt_section_iff hxbase]
      refine hΓ_sm.congr_of_eventuallyEq ?_
      filter_upwards [e.open_baseSet.mem_nhds hxbase] with y hy
      simp [Trivialization.symmL_apply e hy, e.apply_mk_symm hy]
    exact (hsec.congr_of_eventuallyEq (by
      filter_upwards [hZ_eq] with y hy; exact TotalSpace.ext rfl (heq_of_eq hy))).mdifferentiableAt
      (by simp)
  have hbr : mlieBracket I (FiberBundle.extend (E := TangentSpace I) E u)
      (FiberBundle.extend (E := TangentSpace I) E v) x = 0 := by
    rw [hEu.mlieBracket_vectorField_eq hEv]
    exact mlieBracket_coordFrame uq vq hx
  have hu_eq : u = e.symmL ℝ x uq := by
    dsimp [uq];
    rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    exact (e.symm_apply_apply_mk hxbase u).symm
  have hv_eq : v = e.symmL ℝ x vq := by
    dsimp [vq];
    rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    exact (e.symm_apply_apply_mk hxbase v).symm
  have h1 : S.connection (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (FiberBundle.extend (E := TangentSpace I) E v y)) x u =
      S.connection (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (coordFrame (I := I) x vq y)) x (e.symmL ℝ x uq) := by
    rw [← hu_eq]
    have hEq : (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
          (FiberBundle.extend (E := TangentSpace I) E v y)) =ᶠ[𝓝 x]
        (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
          (coordFrame (I := I) x vq y)) := by
      filter_upwards [hEv] with y hy; rw [hy]
    have hmd1 : MDiffAt (T% (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (FiberBundle.extend (E := TangentSpace I) E v y))) x :=
      (hZ_md_of vq).congr_of_eventuallyEq (by
        filter_upwards [hEq] with y hy; exact TotalSpace.ext rfl (heq_of_eq hy))
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f u)
      (S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hmd1 (hZ_md_of vq)
        univ_mem hEq)
  have h2 : S.connection (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (FiberBundle.extend (E := TangentSpace I) E u y)) x v =
      S.connection (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (coordFrame (I := I) x uq y)) x (e.symmL ℝ x vq) := by
    rw [← hv_eq]
    have hEq : (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
          (FiberBundle.extend (E := TangentSpace I) E u y)) =ᶠ[𝓝 x]
        (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
          (coordFrame (I := I) x uq y)) := by
      filter_upwards [hEu] with y hy; rw [hy]
    have hmd2 : MDiffAt (T% (fun y ↦ S.connection (FiberBundle.extend (E := TangentSpace I) E w) y
        (FiberBundle.extend (E := TangentSpace I) E u y))) x :=
      (hZ_md_of uq).congr_of_eventuallyEq (by
        filter_upwards [hEq] with y hy; exact TotalSpace.ext rfl (heq_of_eq hy))
    exact congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x ↦ f v)
      (S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hmd2 (hZ_md_of uq)
        univ_mem hEq)
  simp only [CovariantDerivative.extendCurvature, hbr, map_zero, sub_zero, map_sub, h1, h2]
  rw [hnabla_term uq vq, hnabla_term vq uq]
  simp only [curvInCoord]
  abel

/-! ### Algebraic symmetries of Riemann curvature and basis-independent Ricci trace -/

/-- Trilinearity of `curvInCoord` in `(u, v, w)` on `(extChartAt I q).target`. -/
theorem curvInCoord_add₁ [T2Space M] [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) (u₁ u₂ v w : E) :
    S.curvInCoord q z (u₁ + u₂) v w = S.curvInCoord q z u₁ v w + S.curvInCoord q z u₂ v w := by
  have hopen := isOpen_extChartAt_target (I := I) q
  have hdiff (a : E) : DifferentiableAt ℝ (fun z' ↦ S.christoffel q z' a w) z :=
    ((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := a))).clm_apply
      (contDiffOn_const (c := w))).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hsum : (fun z' ↦ S.christoffel q z' (u₁ + u₂) w) =
      (fun z' ↦ S.christoffel q z' u₁ w) + (fun z' ↦ S.christoffel q z' u₂ w) := by
    funext z'; simp
  dsimp only [curvInCoord]
  rw [hsum, fderiv_add (hdiff u₁) (hdiff u₂)]
  simp only [map_add, add_apply]
  abel

theorem curvInCoord_smul₁ [T2Space M] [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) (r : ℝ) (u v w : E) :
    S.curvInCoord q z (r • u) v w = r • S.curvInCoord q z u v w := by
  have hopen := isOpen_extChartAt_target (I := I) q
  have hdiff : DifferentiableAt ℝ (fun z' ↦ S.christoffel q z' u w) z :=
    ((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := u))).clm_apply
      (contDiffOn_const (c := w))).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
  have hsc : (fun z' ↦ S.christoffel q z' (r • u) w) =
      r • fun z' ↦ S.christoffel q z' u w := by
    funext z'; simp
  dsimp only [curvInCoord]
  rw [hsc, fderiv_const_smul hdiff]
  simp only [map_smul, smul_apply, smul_add, smul_sub]

/-- First Bianchi identity in coordinates: `R_q(z)(u, v) w + R_q(z)(v, w) u + R_q(z)(w,
  u) v = 0`. -/
theorem curvInCoord_bianchi [I.Boundaryless] {q : M} {z : E} (u v w : E) :
    S.curvInCoord q z u v w + S.curvInCoord q z v w u + S.curvInCoord q z w u v = 0 := by
  have hsym (a b : E) : (fun z' ↦ S.christoffel q z' a b) = fun z' ↦ S.christoffel q z' b a := by
    funext z'; exact S.christoffel_symm a b
  simp only [curvInCoord]
  rw [hsym w v, hsym u w, hsym v u, S.christoffel_symm v u, S.christoffel_symm w v,
    S.christoffel_symm u w]
  abel

/-- Metric antisymmetry of curvature in the last two slots (diagonal form):
`G_q(z)(R_q(z)(u, v) w, w) = 0`. -/
theorem metricInCoord_curvInCoord_self [T2Space M] [I.Boundaryless] {q : M} {z : E}
    (hz : z ∈ (extChartAt I q).target) (u v w : E) :
    S.metricInCoord q z (S.curvInCoord q z u v w) w = 0 := by
  have hopen := isOpen_extChartAt_target (I := I) q
  -- Differentiate `F(z') := G_q(z')(w, w)` in directions `u` and `v` using Schwarz's theorem.
  let F : E → ℝ := fun z' ↦ S.metricInCoord q z' w w
  have hF_sm : ContDiffAt ℝ 2 F z :=
    ((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).of_le (by simp)).contDiffAt (hopen.mem_nhds hz)
  have hschwarz : fderiv ℝ (fderiv ℝ F) z u v = fderiv ℝ (fderiv ℝ F) z v u :=
    hF_sm.isSymmSndFDerivAt (by simp) |>.eq u v
  -- Express `fderiv ℝ F z' a = 2 * G_q(z')(Γ_q(z')(a, w), w)` on `φ.target`.
  have hDF (a : E) : (fun z' ↦ fderiv ℝ F z' a) =ᶠ[𝓝 z]
      fun z' ↦ 2 * S.metricInCoord q z' (S.christoffel q z' a w) w := by
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    have h1 := S.fderiv_metricInCoord hz' a w w
    rw [S.metricInCoord_symm q z' w (S.christoffel q z' a w)] at h1
    linarith
  -- Compute `fderiv ℝ (fun z' ↦ G_q(z')(Γ_q(z')(a, w), w)) z b` for any `a, b : E`.
  have hD2 (a b : E) :
      fderiv ℝ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' a w) w) z b =
        S.metricInCoord q z (S.christoffel q z b (S.christoffel q z a w)) w +
          S.metricInCoord q z (S.christoffel q z a w) (S.christoffel q z b w) +
          S.metricInCoord q z (fderiv ℝ (fun z' ↦ S.christoffel q z' a w) z b) w := by
    -- Expand `Γ_q(z')(a, w)` in a finite basis `e_i` of `E` and differentiate term by term.
    let bas := Module.finBasis ℝ E
    let c (i : Fin (Module.finrank ℝ E)) (z' : E) : ℝ := bas.repr (S.christoffel q z' a w) i
    let g_i (i : Fin (Module.finrank ℝ E)) (z' : E) : ℝ := S.metricInCoord q z' (bas i) w
    have hΓ_diff : DifferentiableAt ℝ (fun z' ↦ S.christoffel q z' a w) z :=
      ((((S.contDiffOn_christoffel q).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hc_diff (i) : DifferentiableAt ℝ (c i) z :=
      (LinearMap.toContinuousLinearMap (bas.coord i)).differentiableAt.comp z hΓ_diff
    have hg_diff (i) : DifferentiableAt ℝ (g_i i) z :=
      ((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
        contDiffOn_const).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)
    have hEq : (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' a w) w) =
        fun z' ↦ ∑ i, c i z' * g_i i z' := by
      funext z'
      conv_lhs => rw [← bas.sum_repr (S.christoffel q z' a w)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, c, g_i]
    rw [hEq]
    have hsum_fd : HasFDerivAt (fun z' ↦ ∑ i, c i z' * g_i i z')
        (∑ i, (c i z • fderiv ℝ (g_i i) z + g_i i z • fderiv ℝ (c i) z)) z :=
      HasFDerivAt.fun_sum fun i _ ↦ (hc_diff i).hasFDerivAt.mul (hg_diff i).hasFDerivAt
    rw [hsum_fd.fderiv]
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    have hpart1 : ∑ i, c i z * fderiv ℝ (g_i i) z b =
        S.metricInCoord q z (S.christoffel q z b (S.christoffel q z a w)) w +
          S.metricInCoord q z (S.christoffel q z a w) (S.christoffel q z b w) := by
      have hterm : ∀ i, c i z * fderiv ℝ (g_i i) z b =
          c i z * S.metricInCoord q z (S.christoffel q z b (bas i)) w +
            c i z * S.metricInCoord q z (bas i) (S.christoffel q z b w) := fun i ↦ by
        rw [S.fderiv_metricInCoord hz b (bas i) w]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · conv_rhs => rw [← bas.sum_repr (S.christoffel q z a w)]
        simp only [c, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      · conv_rhs => rw [← bas.sum_repr (S.christoffel q z a w)]
        simp only [c, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hpart2 : ∑ i, g_i i z * fderiv ℝ (c i) z b =
        S.metricInCoord q z (fderiv ℝ (fun z' ↦ S.christoffel q z' a w) z b) w := by
      have hfd_c (i) : fderiv ℝ (c i) z b =
          bas.repr (fderiv ℝ (fun z' ↦ S.christoffel q z' a w) z b) i := by
        have h := ((LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp z
          hΓ_diff.hasFDerivAt).fderiv
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L b) h
      simp_rw [hfd_c]
      conv_rhs => rw [← bas.sum_repr (fderiv ℝ (fun z' ↦ S.christoffel q z' a w) z b)]
      simp only [g_i, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hpart1, hpart2]
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlin (a b : E) : fderiv ℝ (fderiv ℝ F) z b a = fderiv ℝ (fun z' ↦ fderiv ℝ F z' a) z b := by
    have h := (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z hDF_diff.hasFDerivAt
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L b) h.fderiv).symm
  have h1 : fderiv ℝ (fderiv ℝ F) z u v =
      2 * fderiv ℝ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' v w) w) z u := by
    rw [hlin v u, (hDF v).fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' v w) w) z :=
      by
      have h1 : ContDiffOn ℝ ∞ (fun z' ↦ S.christoffel q z' v w) (extChartAt I q).target :=
        ((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := v))).clm_apply
          (contDiffOn_const (c := w))
      have h2 := S.contDiffOn_metricInCoord q
      have h3 : ContDiffAt ℝ ∞ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' v w) w) z :=
        ((h2.contDiffAt (hopen.mem_nhds hz)).clm_apply
          (h1.contDiffAt (hopen.mem_nhds hz))).clm_apply
          (contDiffAt_const (c := w))
      exact h3.differentiableAt (by simp)
    rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul]
  have h2 : fderiv ℝ (fderiv ℝ F) z v u =
      2 * fderiv ℝ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' u w) w) z v := by
    rw [hlin u v, (hDF u).fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' u w) w) z :=
      by
      have h1 : ContDiffOn ℝ ∞ (fun z' ↦ S.christoffel q z' u w) (extChartAt I q).target :=
        ((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := u))).clm_apply
          (contDiffOn_const (c := w))
      have h2 := S.contDiffOn_metricInCoord q
      have h3 : ContDiffAt ℝ ∞ (fun z' ↦ S.metricInCoord q z' (S.christoffel q z' u w) w) z :=
        ((h2.contDiffAt (hopen.mem_nhds hz)).clm_apply
          (h1.contDiffAt (hopen.mem_nhds hz))).clm_apply
          (contDiffAt_const (c := w))
      exact h3.differentiableAt (by simp)
    rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul]
  rw [h1, h2, hD2 v u, hD2 u v] at hschwarz
  have hsym_cross : S.metricInCoord q z (S.christoffel q z v w) (S.christoffel q z u w) =
      S.metricInCoord q z (S.christoffel q z u w) (S.christoffel q z v w) :=
    S.metricInCoord_symm q z _ _
  simp only [curvInCoord, map_sub, map_add, sub_apply, add_apply]
  linarith

/-- Trilinearity of `S.connection.extendCurvature` in its first argument. -/
theorem extendCurvature_add₁ [T2Space M] [I.Boundaryless] (x : M) (u₁ u₂ v w : TangentSpace I x) :
    S.connection.extendCurvature x (u₁ + u₂) v w =
      S.connection.extendCurvature x u₁ v w + S.connection.extendCurvature x u₂ v w := by
  set e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  apply (e.continuousLinearEquivAt ℝ x hxbase).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq e hxbase, map_add]
  dsimp only [e]
  rw [S.triv_extendCurvature_eq_curvInCoord, S.triv_extendCurvature_eq_curvInCoord,
    S.triv_extendCurvature_eq_curvInCoord, map_add]
  exact S.curvInCoord_add₁ (mem_extChartAt_target x) _ _ _ _

theorem extendCurvature_smul₁ [T2Space M] [I.Boundaryless] (x : M) (r : ℝ)
    (u v w : TangentSpace I x) :
    S.connection.extendCurvature x (r • u) v w =
      r • S.connection.extendCurvature x u v w := by
  set e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  apply (e.continuousLinearEquivAt ℝ x hxbase).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq e hxbase, map_smul]
  dsimp only [e]
  rw [S.triv_extendCurvature_eq_curvInCoord, S.triv_extendCurvature_eq_curvInCoord, map_smul]
  exact S.curvInCoord_smul₁ (mem_extChartAt_target x) r _ _ _

/-- **Diagonal metric antisymmetry of Riemann curvature:** `g_x(R(u, v) w, w) = 0`. -/
theorem g_extendCurvature_self [T2Space M] [I.Boundaryless] (x : M) (u v w : TangentSpace I x) :
    S.g x (S.connection.extendCurvature x u v w) w = 0 := by
  set e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hinv (ξ : TangentSpace I x) : e.symmL ℝ x (e.continuousLinearMapAt ℝ x ξ) = ξ := by
    rw [Trivialization.symmL_apply e hxbase, e.continuousLinearMapAt_apply_of_mem ℝ hxbase]
    exact e.symm_apply_apply_mk hxbase ξ
  have h1 := S.metricInCoord_curvInCoord_self (q := x) (mem_extChartAt_target x)
    (e.continuousLinearMapAt ℝ x u) (e.continuousLinearMapAt ℝ x v) (e.continuousLinearMapAt ℝ x w)
  rw [← S.triv_extendCurvature_eq_curvInCoord, metricInCoord_apply, extChartAt_to_inv x,
    hinv, hinv] at h1
  exact h1

/-- **Basis-independence of `S.ricci`.** For any basis `b` of `T_x M`,
`S.ricci x v w = ∑ i, b.coord i (R(b i, v) w)`. -/
theorem ricci_eq_sum_basis [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    S.ricci x v w = ∑ i, b.coord i (S.connection.extendCurvature x (b i) v w) := by
  classical
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun z ↦ S.connection.extendCurvature x z v w
      map_add' := fun z₁ z₂ ↦ S.extendCurvature_add₁ x z₁ z₂ v w
      map_smul' := fun r z ↦ S.extendCurvature_smul₁ x r z v w }
  have h1 : S.ricci x v w = LinearMap.trace ℝ (TangentSpace I x) L := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ (TangentSpace I x)) L]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ricci,
      CovariantDerivative.extendRicci, L, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.coord_apply]
  have h2 : LinearMap.trace ℝ (TangentSpace I x) L =
      ∑ i, b.coord i (S.connection.extendCurvature x (b i) v w) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b L]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, L, LinearMap.coe_mk,
      AddHom.coe_mk, Module.Basis.coord_apply]
  exact h1.trans h2

/-- **4D Null-frame Ricci trace identity.** In a 4-dimensional spacetime, for any null frame
`(e₁, e₂, k, l)` at `x` (`g(e_a, e_b) = δ_{ab}`, `g(k, k) = g(l, l) = 0`, `g(k, l) = -1`,
`g(e_a, k) = g(e_a, l) = 0`), we have
`Ric(k, k) = g(R(e₁, k) k, e₁) + g(R(e₂, k) k, e₂)`. -/
theorem ricci_null_frame [T2Space M] [I.Boundaryless] (hdim : Module.finrank ℝ E = 4)
    {x : M} {e₁ e₂ k l : TangentSpace I x}
    (he₁ : S.g x e₁ e₁ = 1) (he₂ : S.g x e₂ e₂ = 1) (he₁₂ : S.g x e₁ e₂ = 0)
    (hkk : S.g x k k = 0) (hll : S.g x l l = 0) (hkl : S.g x k l = -1)
    (he₁k : S.g x e₁ k = 0) (he₂k : S.g x e₂ k = 0)
    (he₁l : S.g x e₁ l = 0) (he₂l : S.g x e₂ l = 0) :
    S.ricci x k k =
      S.g x (S.connection.extendCurvature x e₁ k k) e₁ +
        S.g x (S.connection.extendCurvature x e₂ k k) e₂ := by
  let vec : Fin 4 → TangentSpace I x := ![e₁, e₂, k, l]
  let dual : Fin 4 → (TangentSpace I x →ₗ[ℝ] ℝ) :=
    ![(S.g x e₁).toLinearMap, (S.g x e₂).toLinearMap, (-(S.g x l)).toLinearMap,
      (-(S.g x k)).toLinearMap]
  have hdual : ∀ i j : Fin 4, dual i (vec j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [vec, dual, he₁, he₂, he₁₂, S.symm x e₂ e₁, hkk, hll, hkl, S.symm x l k,
        he₁k, S.symm x k e₁, he₂k, S.symm x k e₂, he₁l, S.symm x l e₁, he₂l, S.symm x l e₂]
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (dual i) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    simpa [hdual] using h
  have hrank : Module.finrank ℝ (TangentSpace I x) = 4 := by
    have e := (trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    rw [e.finrank_eq, hdim]
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hrank])
  have hb_apply (i : Fin 4) : b i = vec i := by simp [b]
  have hb_coord (i : Fin 4) (ξ : TangentSpace I x) : b.coord i ξ = dual i ξ := by
    conv_rhs => rw [← b.sum_repr ξ]
    simp only [map_sum, map_smul, smul_eq_mul, hb_apply, hdual]
    simp
  rw [S.ricci_eq_sum_basis x b k k]
  simp only [Fin.sum_univ_four, hb_coord, hb_apply, vec, dual, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, ContinuousLinearMap.coe_coe, neg_apply]
  have hkk_curv : S.connection.extendCurvature x k k k = 0 := by
    have h := S.connection.extendCurvature_antisymm x k k k
    have h2 : (2 : ℝ) • S.connection.extendCurvature x k k k = 0 := by
      rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hlk_curv : S.g x (S.connection.extendCurvature x l k k) k = 0 :=
    S.g_extendCurvature_self x l k k
  rw [hkk_curv, map_zero, S.symm x e₁, S.symm x e₂, S.symm x k, hlk_curv]
  ring

/-! ### Covariant derivative along curves, 2-parameter variations, and parallel transport -/

/-- **Covariant derivative along a curve.** Along a curve `γ : ℝ → M` on `s ⊆ ℝ`, `V'` is the
covariant derivative `D_t V` of a field `V(t) ∈ T_{γ t} M` on `s` when for every `t ∈ s`:
`γ` is differentiable within `s` at `t` with velocity `γ'(t)`, and for every vector field `W`
differentiable at `γ t`, `d/dt g(V, W ∘ γ) = g(V', W) + g(V, ∇_{γ'} W)` within `s` at `t`. -/
structure HasCovDerivAlong (γ : ℝ → M)
    (V V' : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ) : Prop where
  mdiff : ∀ t ∈ s, MDiffAt[s] γ t
  hasDerivWithinAt_g : ∀ t ∈ s, ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (γ t) →
    HasDerivWithinAt (fun r ↦ S.g (γ r) (V r) (W (γ r)))
      (S.g (γ t) (V' t) (W (γ t)) +
        S.g (γ t) (V t) (S.connection W (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ)))) s t

/-- **Uniqueness of covariant derivative along a curve.** At any `t ∈ s` with
`UniqueDiffWithinAt ℝ s t`, two covariant derivatives of `V` along `γ` agree at `t`. -/
theorem HasCovDerivAlong.unique {γ : ℝ → M} {V V₁ V₂ : (t : ℝ) → TangentSpace I (γ t)}
    {s : Set ℝ} (h₁ : S.HasCovDerivAlong γ V V₁ s) (h₂ : S.HasCovDerivAlong γ V V₂ s)
    {t : ℝ} (ht : t ∈ s) (hu : UniqueDiffWithinAt ℝ s t) : V₁ t = V₂ t := by
  apply sub_eq_zero.mp
  apply S.nondegenerate (γ t)
  intro w
  have hW : MDiffAt (T% (FiberBundle.extend E w)) (γ t) := mdifferentiableAt_extend I E w
  have hd₁ := h₁.hasDerivWithinAt_g t ht (FiberBundle.extend E w) hW
  have hd₂ := h₂.hasDerivWithinAt_g t ht (FiberBundle.extend E w) hW
  have heq := (hd₁.derivWithin hu).symm.trans (hd₂.derivWithin hu)
  rw [FiberBundle.extend_apply_self] at heq
  simp only [map_sub, sub_apply]
  linarith

/-- Differentiability within `s` of the solution `x(r)` of an invertible linear system
`A(r) *ᵥ x(r) = b(r)` whose entries and right-hand side are differentiable within `s` at `t`. -/
private lemma differentiableWithinAt_of_mulVec_eq {n : ℕ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {x b : ℝ → Fin n → ℝ}
    (hA : ∀ i j, DifferentiableWithinAt ℝ (fun r ↦ A r i j) s t)
    (hb : ∀ i, DifferentiableWithinAt ℝ (fun r ↦ b r i) s t)
    (hdet : (A t).det ≠ 0) (hmul : ∀ r ∈ s, A r *ᵥ x r = b r) (j : Fin n) :
    DifferentiableWithinAt ℝ (fun r ↦ x r j) s t := by
  have hprod : ∀ (u : Finset (Fin n)) (g : Fin n → ℝ → ℝ),
      (∀ k ∈ u, DifferentiableWithinAt ℝ (g k) s t) →
      DifferentiableWithinAt ℝ (fun r ↦ ∏ k ∈ u, g k r) s t := by
    intro u g hg
    induction u using Finset.induction_on with
    | empty => simpa using differentiableWithinAt_const (1 : ℝ)
    | insert k u hk ih =>
      have h1 := hg k (Finset.mem_insert_self k u)
      have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
      exact (h1.mul h2).congr (fun r _ ↦ by simp [Finset.prod_insert hk])
        (by simp [Finset.prod_insert hk])
  have hdet_diff : DifferentiableWithinAt ℝ (fun r ↦ (A r).det) s t := by
    simp_rw [Matrix.det_apply]
    refine DifferentiableWithinAt.fun_sum fun σ _ ↦ ?_
    have hp := hprod Finset.univ (fun k r ↦ A r (σ k) k) fun k _ ↦ hA (σ k) k
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa [h] using hp
    · simpa [h] using hp.neg
  have hcramer_diff : DifferentiableWithinAt ℝ (fun r ↦ (A r).cramer (b r) j) s t := by
    simp_rw [Matrix.cramer_apply, Matrix.det_apply]
    refine DifferentiableWithinAt.fun_sum fun σ _ ↦ ?_
    have hp : DifferentiableWithinAt ℝ
        (fun r ↦ ∏ k, (A r).updateCol j (b r) (σ k) k) s t := by
      refine hprod Finset.univ (fun k r ↦ (A r).updateCol j (b r) (σ k) k) fun k _ ↦ ?_
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateCol_apply] using hb (σ k)
      · simpa [Matrix.updateCol_apply, hk] using hA (σ k) k
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simpa [h] using hp
    · simpa [h] using hp.neg
  have hdiv : DifferentiableWithinAt ℝ (fun r ↦ (A r).cramer (b r) j / (A r).det) s t :=
    hcramer_diff.div hdet_diff hdet
  have hEq : (fun r ↦ x r j) =ᶠ[𝓝[s] t] fun r ↦ (A r).cramer (b r) j / (A r).det := by
    have hdet_ne : ∀ᶠ r in 𝓝[s] t, (A r).det ≠ 0 :=
      hdet_diff.continuousWithinAt.eventually_ne hdet
    filter_upwards [self_mem_nhdsWithin, hdet_ne] with r hr hrdet
    have h2 : (A r).cramer (b r) j = (A r).det * x r j := by
      rw [← hmul r hr, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [h2, mul_div_cancel_left₀ _ hrdet]
  exact hdiv.congr_of_eventuallyEq hEq (hEq.eq_of_nhdsWithin ht)

/-- **Coordinate characterization of covariant derivative along a curve.** When `γ` maps `s` into
`(chartAt H q).source` and `s` has `UniqueDiffOn ℝ s`, letting `α = extChartAt I q ∘ γ` and
`Vq t = triv_q (V t)`, `V'` is the covariant derivative of `V` along `γ` on `s` if and only if
`α` is differentiable within `s` and `Vq'(t) + Γ_q(α t)(α'(t), Vq(t)) = V'q(t)` for all `t ∈ s`. -/
theorem hasCovDerivAlong_iff_coord [I.Boundaryless] {q : M} {γ : ℝ → M}
    {V V' : (t : ℝ) → TangentSpace I (γ t)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγ_src : ∀ t ∈ s, γ t ∈ (chartAt H q).source) :
    S.HasCovDerivAlong γ V V' s ↔
      let α : ℝ → E := extChartAt I q ∘ γ
      let e := trivializationAt E (TangentSpace I) q
      let Vq : ℝ → E := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (V t)
      let V'q : ℝ → E := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (V' t)
      (∀ t ∈ s, DifferentiableWithinAt ℝ α s t) ∧
      (∀ t ∈ s, HasDerivWithinAt Vq
        (V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t)) s t) := by
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set α : ℝ → E := φ ∘ γ
  set Vq : ℝ → E := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (V t)
  set V'q : ℝ → E := fun t ↦ e.continuousLinearMapAt ℝ (γ t) (V' t)
  have hα_target (t : ℝ) (ht : t ∈ s) : α t ∈ φ.target :=
    φ.map_source (by simpa [φ, extChartAt_source] using hγ_src t ht)
  have hbase (t : ℝ) (ht : t ∈ s) : γ t ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hγ_src t ht
  have hinv_V (t : ℝ) (ht : t ∈ s) : e.symmL ℝ (γ t) (Vq t) = V t := by
    dsimp [Vq]
    rw [Trivialization.symmL_apply e (hbase t ht),
      e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
    exact e.symm_apply_apply_mk (hbase t ht) (V t)
  have hinv_V' (t : ℝ) (ht : t ∈ s) : e.symmL ℝ (γ t) (V'q t) = V' t := by
    dsimp [V'q]
    rw [Trivialization.symmL_apply e (hbase t ht),
      e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
    exact e.symm_apply_apply_mk (hbase t ht) (V' t)
  have hφ_inv (t : ℝ) (ht : t ∈ s) : φ.symm (α t) = γ t :=
    φ.left_inv (by simpa [φ, extChartAt_source] using hγ_src t ht)
  have hα_deriv_eq (t : ℝ) (ht : t ∈ s) (hmd : MDiffAt[s] γ t) :
      HasDerivWithinAt α
        (e.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ))) s t := by
    have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (γ t) (e.continuousLinearMapAt ℝ (γ t)) := by
      refine (hasMFDerivAt_extChartAt (I := I) (hγ_src t ht)).congr_mfderiv ?_
      ext w
      rw [mfderiv_chartAt_eq_tangentCoordChange (hγ_src t ht),
        TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (hγ_src t ht)]
    have hfd : HasFDerivWithinAt α
        (e.continuousLinearMapAt ℝ (γ t) ∘L mfderivWithin 𝓘(ℝ, ℝ) I γ s t) s t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
        (hφd.comp_hasMFDerivWithinAt t hmd.hasMFDerivWithinAt)
    exact hfd.hasDerivWithinAt
  let bas := Module.finBasis ℝ E
  constructor
  · intro hcov
    have hα_diff : ∀ t ∈ s, DifferentiableWithinAt ℝ α s t := fun t ht ↦
      (hα_deriv_eq t ht (hcov.mdiff t ht)).differentiableWithinAt
    refine ⟨hα_diff, fun t ht ↦ ?_⟩
    -- Use `G_q(α r)(Vq r, bas i) = S.g (γ r) (V r) (coordFrame q (bas i) (γ r))`, which is
    -- differentiable within `s` at `t` by `hcov`, and invert the smooth Gram matrix `M(r)`.
    let Mmat (r : ℝ) : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      Matrix.of fun i j ↦ S.metricInCoord q (α r) (bas j) (bas i)
    let rhs (r : ℝ) (i : Fin (Module.finrank ℝ E)) : ℝ :=
      S.g (γ r) (V r) (coordFrame (I := I) q (bas i) (γ r))
    have hM_mul : ∀ r ∈ s, Mmat r *ᵥ (fun j ↦ bas.repr (Vq r) j) = rhs r := by
      intro r hr
      ext i
      simp only [Matrix.mulVec, dotProduct, Mmat, Matrix.of_apply, rhs, metricInCoord_apply,
        coordFrame]
      dsimp only [φ] at hφ_inv
      rw [hφ_inv r hr]
      conv_rhs => rw [← hinv_V r hr, ← bas.sum_repr (Vq r)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hM_det : (Mmat t).det ≠ 0 := by
      by_contra hdet0
      obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      set u : E := ∑ j, c j • bas j
      have hu0 : ∀ w : E, S.metricInCoord q (α t) u w = 0 := by
        intro w
        rw [← bas.sum_repr w]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := congrFun hc0 i
        simp only [Matrix.mulVec, dotProduct, Mmat, Matrix.of_apply, Pi.zero_apply] at hi
        have hsum : S.metricInCoord q (α t) u (bas i) = 0 := by
          simp only [u, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
          simpa [mul_comm] using hi
        simp [hsum]
      have hu_eq0 := S.metricInCoord_nondegenerate (hα_target t ht) hu0
      apply hc_ne
      funext j
      have := congrArg (fun v ↦ bas.repr v j) hu_eq0
      simpa [u, Finsupp.single_apply] using this
    have hM_diff (i j) : DifferentiableWithinAt ℝ (fun r ↦ Mmat r i j) s t := by
      have hg : DifferentiableAt ℝ (fun z' ↦ S.metricInCoord q z' (bas j) (bas i)) (α t) :=
        ((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas j))).clm_apply
          (contDiffOn_const (c := bas i))).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).differentiableAt (by simp)
      exact hg.comp_differentiableWithinAt t (hα_diff t ht)
    have hrhs_hd (i) : HasDerivWithinAt (fun r ↦ rhs r i)
        (S.metricInCoord q (α t) (V'q t) (bas i) +
          S.metricInCoord q (α t) (Vq t) (S.christoffel q (α t) (derivWithin α s t) (bas i)))
        s t := by
      have h1 := hcov.hasDerivWithinAt_g t ht (coordFrame (I := I) q (bas i))
        (mdifferentiableAt_coordFrame (bas i) (hγ_src t ht))
      have hα' : derivWithin α s t =
          e.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ)) :=
        (hα_deriv_eq t ht (hcov.mdiff t ht)).derivWithin (hs t ht)
      have hvel_eq : mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ) = e.symmL ℝ (γ t) (derivWithin α s t) :=
        by
        rw [hα', Trivialization.symmL_apply e (hbase t ht),
          e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
        exact (e.symm_apply_apply_mk (hbase t ht) _).symm
      have hinv (ξ : TangentSpace I (γ t)) :
          e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) ξ) = ξ := by
        rw [Trivialization.symmL_apply e (hbase t ht),
          e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
        exact e.symm_apply_apply_mk (hbase t ht) ξ
      refine h1.congr_deriv ?_
      rw [S.christoffel_apply (hα_target t ht)]
      dsimp only [φ] at hφ_inv
      rw [metricInCoord_apply, metricInCoord_apply, hφ_inv t ht, ← hvel_eq,
        hinv_V' t ht, hinv_V t ht, hinv]
      rfl
    have hVq_diff : DifferentiableWithinAt ℝ Vq s t := by
      have hcoord_diff (j) : DifferentiableWithinAt ℝ (fun r ↦ bas.repr (Vq r) j) s t :=
        differentiableWithinAt_of_mulVec_eq ht hM_diff
          (fun i ↦ (hrhs_hd i).differentiableWithinAt) hM_det hM_mul j
      have hEq : Vq = fun r ↦ ∑ j, bas.repr (Vq r) j • bas j := by
        funext r; exact (bas.sum_repr (Vq r)).symm
      rw [hEq]
      exact DifferentiableWithinAt.fun_sum fun j _ ↦ (hcoord_diff j).smul_const (bas j)
    -- Now differentiate `r ↦ G_q(α r)(Vq r, bas i) = rhs r i` directly to identify `derivWithin Vq
    -- s t`.
    set w0 : E := derivWithin Vq s t
    have hVq_hd : HasDerivWithinAt Vq w0 s t := hVq_diff.hasDerivWithinAt
    suffices hweq : w0 = V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t) by
      rwa [← hweq]
    apply sub_eq_zero.mp
    apply S.metricInCoord_nondegenerate (hα_target t ht)
    intro w
    rw [← bas.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices hi : S.metricInCoord q (α t)
        (w0 - (V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t))) (bas i) = 0 by
      rw [hi, mul_zero]
    -- Compute `HasDerivWithinAt (rhs · i)` directly via `hVq_hd` and `hα_diff`.
    have hG_at : HasDerivWithinAt (fun r ↦ S.metricInCoord q (α r) (Vq r) (bas i))
        (S.metricInCoord q (α t) w0 (bas i) +
          S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (Vq t)) (bas i) +
          S.metricInCoord q (α t) (Vq t) (S.christoffel q (α t) (derivWithin α s t) (bas i)))
        s t := by
      have hEq : (fun r ↦ S.metricInCoord q (α r) (Vq r) (bas i)) =
          fun r ↦ ∑ j, bas.repr (Vq r) j * S.metricInCoord q (α r) (bas j) (bas i) := by
        funext r
        conv_lhs => rw [← bas.sum_repr (Vq r)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      rw [hEq]
      have hterm (j) : HasDerivWithinAt
          (fun r ↦ bas.repr (Vq r) j * S.metricInCoord q (α r) (bas j) (bas i))
          (bas.repr w0 j * S.metricInCoord q (α t) (bas j) (bas i) +
            bas.repr (Vq t) j *
              (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas j)) (bas i) +
                S.metricInCoord q (α t) (bas j)
                  (S.christoffel q (α t) (derivWithin α s t) (bas i)))) s t := by
        have hc : HasDerivWithinAt (fun r ↦ bas.repr (Vq r) j) (bas.repr w0 j) s t :=
          (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivWithinAt t hVq_hd
        have hg_fd : HasFDerivAt (fun z' ↦ S.metricInCoord q z' (bas j) (bas i))
            (fderiv ℝ (fun z' ↦ S.metricInCoord q z' (bas j) (bas i)) (α t)) (α t) :=
          (((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
            contDiffOn_const).contDiffAt
            ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).differentiableAt
            (by simp)).hasFDerivAt
        have hg : HasDerivWithinAt (fun r ↦ S.metricInCoord q (α r) (bas j) (bas i))
            (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas j)) (bas i) +
              S.metricInCoord q (α t) (bas j)
                (S.christoffel q (α t) (derivWithin α s t) (bas i))) s t := by
          rw [← S.fderiv_metricInCoord (hα_target t ht) (derivWithin α s t) (bas j) (bas i)]
          exact hg_fd.comp_hasDerivWithinAt t (hα_diff t ht).hasDerivWithinAt
        exact hc.mul hg
      have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
      refine hsum.congr_deriv ?_
      simp only [Finset.sum_add_distrib, mul_add]
      have s1 : ∑ j, bas.repr w0 j * S.metricInCoord q (α t) (bas j) (bas i) =
          S.metricInCoord q (α t) w0 (bas i) := by
        conv_rhs => rw [← bas.sum_repr w0]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      have s2 : ∑ j, bas.repr (Vq t) j *
          S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas j)) (bas i) =
          S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (Vq t)) (bas i) := by
        conv_rhs => rw [← bas.sum_repr (Vq t)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      have s3 : ∑ j, bas.repr (Vq t) j *
          S.metricInCoord q (α t) (bas j) (S.christoffel q (α t) (derivWithin α s t) (bas i)) =
          S.metricInCoord q (α t) (Vq t) (S.christoffel q (α t) (derivWithin α s t) (bas i)) := by
        conv_rhs => rw [← bas.sum_repr (Vq t)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      rw [s1, s2, s3]
      ring
    have hEq_rhs : EqOn (fun r ↦ rhs r i) (fun r ↦ S.metricInCoord q (α r) (Vq r) (bas i)) s := by
      intro r hr
      dsimp only [rhs, coordFrame]
      rw [metricInCoord_apply, hφ_inv r hr, hinv_V r hr]
    have hG_at' := hG_at.congr hEq_rhs (hEq_rhs ht)
    have huniq := (hG_at'.derivWithin (hs t ht)).symm.trans ((hrhs_hd i).derivWithin (hs t ht))
    simp only [map_sub, sub_apply]
    linarith
  · -- Converse: coordinate ODE implies weak metric compatibility for all `W`!
    rintro ⟨hα_diff, hVq_ode⟩
    have hmd_γ : ∀ t ∈ s, MDiffAt[s] γ t := fun t ht ↦ by
      have hsymm : MDiffAt φ.symm (α t) :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).mdifferentiableAt one_ne_zero
      have hcomp : MDiffAt[s] (φ.symm ∘ α) t :=
        hsymm.comp_mdifferentiableWithinAt t
          (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hα_diff t ht))
      exact hcomp.congr (fun r hr ↦ (hφ_inv r hr).symm) (hφ_inv t ht).symm
    refine ⟨hmd_γ, fun t ht W hW ↦ ?_⟩
    set Wq : E → E := coordVec (I := I) q W
    have hWq_diff : DifferentiableAt ℝ Wq (α t) := by
      have hsymm : MDiffAt φ.symm (α t) :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).mdifferentiableAt one_ne_zero
      have hW_triv : MDiffAt (fun y ↦ (e ⟨y, W y⟩).2) (γ t) :=
        (e.mdifferentiableAt_section_iff I W (hbase t ht)).mp hW
      have h1 : MDiffAt ((fun y ↦ (e ⟨y, W y⟩).2) ∘ φ.symm) (α t) := by
        have h' : MDiffAt (fun y ↦ (e ⟨y, W y⟩).2) (φ.symm (α t)) := by rwa [hφ_inv t ht]
        exact h'.comp (α t) hsymm
      have heq : Wq =ᶠ[𝓝 (α t)] (fun y ↦ (e ⟨y, W y⟩).2) ∘ φ.symm := by
        filter_upwards [(isOpen_extChartAt_target q).mem_nhds (hα_target t ht)] with z hz
        have hzbase : φ.symm z ∈ e.baseSet := by
          simpa [φ, e, TangentBundle.trivializationAt_baseSet,
            extChartAt_source] using φ.map_target hz
        simp only [Wq, coordVec, Function.comp_apply]
        exact e.continuousLinearMapAt_apply_of_mem ℝ hzbase _
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).congr_of_eventuallyEq heq
    have hWα_hd : HasDerivWithinAt (Wq ∘ α) (fderiv ℝ Wq (α t) (derivWithin α s t)) s t :=
      hWq_diff.hasFDerivAt.comp_hasDerivWithinAt t (hα_diff t ht).hasDerivWithinAt
    -- Differentiate `r ↦ G_q(α r)(Vq r, Wq (α r))` by basis expansion.
    have hG_hd : HasDerivWithinAt (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq (α r)))
        (S.metricInCoord q (α t) (V'q t) (Wq (α t)) +
          S.metricInCoord q (α t) (Vq t)
            (fderiv ℝ Wq (α t) (derivWithin α s t) +
              S.christoffel q (α t) (derivWithin α s t) (Wq (α t)))) s t := by
      have hEq : (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq (α r))) =
          fun r ↦ ∑ i, ∑ j, (bas.repr (Vq r) i * bas.repr (Wq (α r)) j) *
            S.metricInCoord q (α r) (bas i) (bas j) := by
        funext r
        conv_lhs => rw [← bas.sum_repr (Vq r), ← bas.sum_repr (Wq (α r))]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hEq]
      have hterm (i j) : HasDerivWithinAt
          (fun r ↦ (bas.repr (Vq r) i * bas.repr (Wq (α r)) j) *
            S.metricInCoord q (α r) (bas i) (bas j))
          ((bas.repr (V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t)) i *
              bas.repr (Wq (α t)) j +
            bas.repr (Vq t) i * bas.repr (fderiv ℝ Wq (α t) (derivWithin α s t)) j) *
              S.metricInCoord q (α t) (bas i) (bas j) +
            (bas.repr (Vq t) i * bas.repr (Wq (α t)) j) *
              (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas i)) (bas j) +
                S.metricInCoord q (α t) (bas i)
                  (S.christoffel q (α t) (derivWithin α s t) (bas j)))) s t := by
        have hV_i :=
          (LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivWithinAt
          t (hVq_ode t ht)
        have hW_j :=
          (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivWithinAt
          t hWα_hd
        have hg_fd : HasFDerivAt (fun z' ↦ S.metricInCoord q z' (bas i) (bas j))
            (fderiv ℝ (fun z' ↦ S.metricInCoord q z' (bas i) (bas j)) (α t)) (α t) :=
          (((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
            contDiffOn_const).contDiffAt
            ((isOpen_extChartAt_target q).mem_nhds (hα_target t ht))).differentiableAt
            (by simp)).hasFDerivAt
        have hg := hg_fd.comp_hasDerivWithinAt t (hα_diff t ht).hasDerivWithinAt
        rw [S.fderiv_metricInCoord (hα_target t ht) (derivWithin α s t) (bas i) (bas j)] at hg
        exact (hV_i.mul hW_j).mul hg
      have hsum : HasDerivWithinAt
          (fun r ↦ ∑ i, ∑ j, (bas.repr (Vq r) i * bas.repr (Wq (α r)) j) *
            S.metricInCoord q (α r) (bas i) (bas j))
          (∑ i, ∑ j,
            ((bas.repr (V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t)) i *
                bas.repr (Wq (α t)) j +
              bas.repr (Vq t) i * bas.repr (fderiv ℝ Wq (α t) (derivWithin α s t)) j) *
                S.metricInCoord q (α t) (bas i) (bas j) +
              (bas.repr (Vq t) i * bas.repr (Wq (α t)) j) *
                (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas i))
                  (bas j) +
                  S.metricInCoord q (α t) (bas i)
                    (S.christoffel q (α t) (derivWithin α s t) (bas j))))) s t :=
        HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ hterm i j
      refine hsum.congr_deriv ?_
      -- Reassemble the double sum into the bilinear expression.
      have hbil (a b : E) : S.metricInCoord q (α t) a b =
          ∑ i, ∑ j, (bas.repr a i * bas.repr b j) * S.metricInCoord q (α t) (bas i) (bas j) := by
        conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have h1 : S.metricInCoord q (α t) (V'q t - S.christoffel q (α t) (derivWithin α s t) (Vq t))
          (Wq (α t)) +
        S.metricInCoord q (α t) (Vq t) (fderiv ℝ Wq (α t) (derivWithin α s t)) +
        S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (Vq t)) (Wq (α t)) +
        S.metricInCoord q (α t) (Vq t) (S.christoffel q (α t) (derivWithin α s t) (Wq (α t))) =
        S.metricInCoord q (α t) (V'q t) (Wq (α t)) +
          S.metricInCoord q (α t) (Vq t)
            (fderiv ℝ Wq (α t) (derivWithin α s t) +
              S.christoffel q (α t) (derivWithin α s t) (Wq (α t))) := by
        simp only [map_sub, map_add, sub_apply]; ring
      rw [← h1]
      have hgam1 : S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (Vq t))
          (Wq (α t)) = ∑ i, ∑ j, (bas.repr (Vq t) i * bas.repr (Wq (α t)) j) *
            S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s t) (bas i)) (bas j) :=
              by
        conv_lhs => rw [← bas.sum_repr (Vq t), ← bas.sum_repr (Wq (α t))]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hgam2 : S.metricInCoord q (α t) (Vq t)
          (S.christoffel q (α t) (derivWithin α s t) (Wq (α t))) =
          ∑ i, ∑ j, (bas.repr (Vq t) i * bas.repr (Wq (α t)) j) *
            S.metricInCoord q (α t) (bas i) (S.christoffel q (α t) (derivWithin α s t) (bas j)) :=
              by
        conv_lhs => rw [← bas.sum_repr (Vq t), ← bas.sum_repr (Wq (α t))]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hbil (V'q t - _) _, hbil (Vq t) _, hgam1, hgam2]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    -- Match `G_q(α r)(Vq r, Wq (α r)) = S.g (γ r) (V r) (W (γ r))` on `s`, and match the
    -- derivative.
    have hEq_fun : EqOn (fun r ↦ S.g (γ r) (V r) (W (γ r)))
        (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq (α r))) s := by
      intro r hr
      have hinvW : e.symmL ℝ (γ r) (e.continuousLinearMapAt ℝ (γ r) (W (γ r))) = W (γ r) := by
        rw [Trivialization.symmL_apply e (hbase r hr),
          e.continuousLinearMapAt_apply_of_mem ℝ (hbase r hr)]
        exact e.symm_apply_apply_mk (hbase r hr) (W (γ r))
      change S.g (γ r) (V r) (W (γ r)) =
        S.g (φ.symm (α r)) (e.symmL ℝ (φ.symm (α r)) (Vq r))
          (e.symmL ℝ (φ.symm (α r)) (e.continuousLinearMapAt ℝ (φ.symm (α r)) (W (φ.symm (α r)))))
      rw [hφ_inv r hr, hinv_V r hr, hinvW]
    have hα' : derivWithin α s t =
        e.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ)) :=
      (hα_deriv_eq t ht (hmd_γ t ht)).derivWithin (hs t ht)
    have hconn := S.triv_connection_eq (hγ_src t ht) hW (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ))
    have hWq_t : Wq (α t) = e.continuousLinearMapAt ℝ (γ t) (W (γ t)) := by
      dsimp only [Wq, coordVec]
      rw [hφ_inv t ht]
    have hinv (ξ : TangentSpace I (γ t)) :
        e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) ξ) = ξ := by
      rw [Trivialization.symmL_apply e (hbase t ht),
        e.continuousLinearMapAt_apply_of_mem ℝ (hbase t ht)]
      exact e.symm_apply_apply_mk (hbase t ht) ξ
    refine (hG_hd.congr hEq_fun (hEq_fun ht)).congr_deriv ?_
    have hconn' : fderiv ℝ Wq (α t) (derivWithin α s t) +
        S.christoffel q (α t) (derivWithin α s t) (Wq (α t)) =
        e.continuousLinearMapAt ℝ (γ t) (S.connection W (γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ))) := by
      rw [hα', hWq_t]
      exact hconn.symm
    rw [hconn']
    change S.g (φ.symm (α t)) (e.symmL ℝ (φ.symm (α t)) (V'q t))
        (e.symmL ℝ (φ.symm (α t)) (Wq (α t))) +
      S.g (φ.symm (α t)) (e.symmL ℝ (φ.symm (α t)) (Vq t))
        (e.symmL ℝ (φ.symm (α t)) (e.continuousLinearMapAt ℝ (γ t)
          (S.connection W (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ s t (1 : ℝ))))) = _
    rw [hφ_inv t ht, hWq_t, hinv_V' t ht, hinv_V t ht, hinv, hinv]

/-- **Metric product rule along a curve:** `d/dt g(V, W) = g(D_t V, W) + g(V, D_t W)`. -/
theorem hasDerivWithinAt_g_of_hasCovDerivAlong [I.Boundaryless] {γ : ℝ → M}
    {V V' W W' : (t : ℝ) → TangentSpace I (γ t)} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hV : S.HasCovDerivAlong γ V V' s) (hW : S.HasCovDerivAlong γ W W' s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ S.g (γ r) (V r) (W r))
      (S.g (γ t) (V' t) (W t) + S.g (γ t) (V t) (W' t)) s t := by
  set q := γ t
  have hγ_cont : ContinuousWithinAt γ s t := (hV.mdiff t ht).continuousWithinAt
  have hU_mem : γ ⁻¹' (chartAt H q).source ∈ 𝓝[s] t :=
    hγ_cont.preimage_mem_nhdsWithin (chart_source_mem_nhds H q)
  obtain ⟨U, hUopen, htU, hUsub⟩ := mem_nhdsWithin.mp hU_mem
  set s' : Set ℝ := s ∩ U
  have hs'_nhds : s' ∈ 𝓝[s] t :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hUopen.mem_nhds htU))
  have hs'_uniq : UniqueDiffOn ℝ s' := fun r hr ↦
    (hs r hr.1).inter (hUopen.mem_nhds hr.2)
  have hγ_src : ∀ r ∈ s', γ r ∈ (chartAt H q).source := fun r hr ↦ hUsub ⟨hr.2, hr.1⟩
  have hV' : S.HasCovDerivAlong γ V V' s' :=
    ⟨fun r hr ↦ (hV.mdiff r hr.1).mono inter_subset_left, fun r hr Z hZ ↦ by
      have h1 := (hV.hasDerivWithinAt_g r hr.1 Z hZ).mono (s := s') inter_subset_left
      have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ s' r = mfderivWithin 𝓘(ℝ, ℝ) I γ s r :=
        mfderivWithin_inter (hUopen.mem_nhds hr.2)
      rwa [← hmf] at h1⟩
  have hW' : S.HasCovDerivAlong γ W W' s' :=
    ⟨fun r hr ↦ (hW.mdiff r hr.1).mono inter_subset_left, fun r hr Z hZ ↦ by
      have h1 := (hW.hasDerivWithinAt_g r hr.1 Z hZ).mono (s := s') inter_subset_left
      have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ s' r = mfderivWithin 𝓘(ℝ, ℝ) I γ s r :=
        mfderivWithin_inter (hUopen.mem_nhds hr.2)
      rwa [← hmf] at h1⟩
  obtain ⟨hα_diff, hV_ode⟩ := (S.hasCovDerivAlong_iff_coord hs'_uniq hγ_src).mp hV'
  obtain ⟨_, hW_ode⟩ := (S.hasCovDerivAlong_iff_coord hs'_uniq hγ_src).mp hW'
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set α : ℝ → E := φ ∘ γ
  set Vq : ℝ → E := fun r ↦ e.continuousLinearMapAt ℝ (γ r) (V r)
  set V'q : ℝ → E := fun r ↦ e.continuousLinearMapAt ℝ (γ r) (V' r)
  set Wq : ℝ → E := fun r ↦ e.continuousLinearMapAt ℝ (γ r) (W r)
  set W'q : ℝ → E := fun r ↦ e.continuousLinearMapAt ℝ (γ r) (W' r)
  have ht' : t ∈ s' := ⟨ht, htU⟩
  have hα_t : α t ∈ φ.target := φ.map_source (by simpa [φ, extChartAt_source] using hγ_src t ht')
  let bas := Module.finBasis ℝ E
  have hEq_bil (a b : E) (z : E) : S.metricInCoord q z a b =
      ∑ i, ∑ j, (bas.repr a i * bas.repr b j) * S.metricInCoord q z (bas i) (bas j) := by
    conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hG_hd : HasDerivWithinAt (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq r))
      (S.metricInCoord q (α t) (V'q t) (Wq t) + S.metricInCoord q (α t) (Vq t) (W'q t)) s' t := by
    have hEq : (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq r)) =
        fun r ↦ ∑ i, ∑ j, (bas.repr (Vq r) i * bas.repr (Wq r) j) *
          S.metricInCoord q (α r) (bas i) (bas j) := by
      funext r
      exact hEq_bil (Vq r) (Wq r) (α r)
    rw [hEq]
    have hterm (i j) : HasDerivWithinAt
        (fun r ↦ (bas.repr (Vq r) i * bas.repr (Wq r) j) *
          S.metricInCoord q (α r) (bas i) (bas j))
        ((bas.repr (V'q t - S.christoffel q (α t) (derivWithin α s' t) (Vq t)) i *
            bas.repr (Wq t) j +
          bas.repr (Vq t) i *
            bas.repr (W'q t - S.christoffel q (α t) (derivWithin α s' t) (Wq t)) j) *
            S.metricInCoord q (α t) (bas i) (bas j) +
          (bas.repr (Vq t) i * bas.repr (Wq t) j) *
            (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s' t) (bas i)) (bas j) +
              S.metricInCoord q (α t) (bas i)
                (S.christoffel q (α t) (derivWithin α s' t) (bas j)))) s' t := by
      have hVi := (LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivWithinAt
        t (hV_ode t ht')
      have hWj := (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivWithinAt
        t (hW_ode t ht')
      have hg_fd : HasFDerivAt (fun z' ↦ S.metricInCoord q z' (bas i) (bas j))
          (fderiv ℝ (fun z' ↦ S.metricInCoord q z' (bas i) (bas j)) (α t)) (α t) :=
        (((((S.contDiffOn_metricInCoord q).clm_apply contDiffOn_const).clm_apply
          contDiffOn_const).contDiffAt
          ((isOpen_extChartAt_target q).mem_nhds hα_t)).differentiableAt (by simp)).hasFDerivAt
      have hg := hg_fd.comp_hasDerivWithinAt t (hα_diff t ht').hasDerivWithinAt
      rw [S.fderiv_metricInCoord hα_t (derivWithin α s' t) (bas i) (bas j)] at hg
      exact (hVi.mul hWj).mul hg
    have hsum : HasDerivWithinAt
        (fun r ↦ ∑ i, ∑ j, (bas.repr (Vq r) i * bas.repr (Wq r) j) *
          S.metricInCoord q (α r) (bas i) (bas j))
        (∑ i, ∑ j,
          ((bas.repr (V'q t - S.christoffel q (α t) (derivWithin α s' t) (Vq t)) i *
              bas.repr (Wq t) j +
            bas.repr (Vq t) i *
              bas.repr (W'q t - S.christoffel q (α t) (derivWithin α s' t) (Wq t)) j) *
              S.metricInCoord q (α t) (bas i) (bas j) +
            (bas.repr (Vq t) i * bas.repr (Wq t) j) *
              (S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s' t) (bas i))
                (bas j) +
                S.metricInCoord q (α t) (bas i)
                  (S.christoffel q (α t) (derivWithin α s' t) (bas j))))) s' t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ hterm i j
    refine hsum.congr_deriv ?_
    have hbil (a b : E) : S.metricInCoord q (α t) a b =
        ∑ i, ∑ j, (bas.repr a i * bas.repr b j) * S.metricInCoord q (α t) (bas i) (bas j) :=
      hEq_bil a b (α t)
    have hcancel :
        S.metricInCoord q (α t) (V'q t - S.christoffel q (α t) (derivWithin α s' t) (Vq t)) (Wq t) +
        S.metricInCoord q (α t) (Vq t) (W'q t - S.christoffel q (α t) (derivWithin α s' t) (Wq t)) +
        S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s' t) (Vq t)) (Wq t) +
        S.metricInCoord q (α t) (Vq t) (S.christoffel q (α t) (derivWithin α s' t) (Wq t)) =
        S.metricInCoord q (α t) (V'q t) (Wq t) + S.metricInCoord q (α t) (Vq t) (W'q t) := by
      simp only [map_sub, sub_apply]; ring
    rw [← hcancel]
    have hgam1 : S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s' t) (Vq t))
        (Wq t) = ∑ i, ∑ j, (bas.repr (Vq t) i * bas.repr (Wq t) j) *
          S.metricInCoord q (α t) (S.christoffel q (α t) (derivWithin α s' t) (bas i)) (bas j) := by
      conv_lhs => rw [← bas.sum_repr (Vq t), ← bas.sum_repr (Wq t)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hgam2 : S.metricInCoord q (α t) (Vq t)
        (S.christoffel q (α t) (derivWithin α s' t) (Wq t)) =
        ∑ i, ∑ j, (bas.repr (Vq t) i * bas.repr (Wq t) j) *
          S.metricInCoord q (α t) (bas i) (S.christoffel q (α t) (derivWithin α s' t) (bas j)) := by
      conv_lhs => rw [← bas.sum_repr (Vq t), ← bas.sum_repr (Wq t)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hbil (V'q t - _) _, hbil (Vq t) _, hgam1, hgam2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hEq_fun : EqOn (fun r ↦ S.g (γ r) (V r) (W r))
      (fun r ↦ S.metricInCoord q (α r) (Vq r) (Wq r)) s' := by
    intro r hr
    have hrbase : γ r ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using hγ_src r hr
    have hinv (ξ : TangentSpace I (γ r)) :
        e.symmL ℝ (γ r) (e.continuousLinearMapAt ℝ (γ r) ξ) = ξ := by
      rw [Trivialization.symmL_apply e hrbase, e.continuousLinearMapAt_apply_of_mem ℝ hrbase]
      exact e.symm_apply_apply_mk hrbase ξ
    change S.g (γ r) (V r) (W r) =
      S.g (φ.symm (φ (γ r))) (e.symmL ℝ (φ.symm (φ (γ r))) (e.continuousLinearMapAt ℝ (γ r) (V r)))
        (e.symmL ℝ (φ.symm (φ (γ r))) (e.continuousLinearMapAt ℝ (γ r) (W r)))
    rw [φ.left_inv (by simpa [φ, extChartAt_source] using hγ_src r hr), hinv, hinv]
  have hbase_t : γ t ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hγ_src t ht'
  have hinv_t (ξ : TangentSpace I (γ t)) :
      e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t) ξ) = ξ := by
    rw [Trivialization.symmL_apply e hbase_t, e.continuousLinearMapAt_apply_of_mem ℝ hbase_t]
    exact e.symm_apply_apply_mk hbase_t ξ
  have hval : S.metricInCoord q (α t) (V'q t) (Wq t) + S.metricInCoord q (α t) (Vq t) (W'q t) =
      S.g (γ t) (V' t) (W t) + S.g (γ t) (V t) (W' t) := by
    change S.g (φ.symm (φ (γ t)))
        (e.symmL ℝ (φ.symm (φ (γ t))) (e.continuousLinearMapAt ℝ (γ t) (V' t)))
        (e.symmL ℝ (φ.symm (φ (γ t))) (e.continuousLinearMapAt ℝ (γ t) (W t))) +
      S.g (φ.symm (φ (γ t)))
        (e.symmL ℝ (φ.symm (φ (γ t))) (e.continuousLinearMapAt ℝ (γ t) (V t)))
        (e.symmL ℝ (φ.symm (φ (γ t))) (e.continuousLinearMapAt ℝ (γ t) (W' t))) = _
    rw [φ.left_inv (by simpa [φ, extChartAt_source] using hγ_src t ht'), hinv_t, hinv_t, hinv_t,
      hinv_t]
  have h1 := (hG_hd.congr hEq_fun (hEq_fun ht')).congr_deriv hval
  exact (hasDerivWithinAt_inter (hUopen.mem_nhds htU)).mp h1

/-! ### 2-parameter coordinate variation symmetry and curvature commutator -/

/-- **Coordinate symmetry lemma for 2-parameter variations:** for a `C^2` map `α : ℝ × ℝ → E` into
`(extChartAt I q).target`, `D_s (∂_t α) = D_t (∂_s α)` in coordinates. -/
theorem coord_variation_symm [I.Boundaryless] {q : M} {α : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hα : ContDiffAt ℝ 2 α p) :
    let αs : ℝ × ℝ → E := fun x ↦ deriv (fun s ↦ α (s, x.2)) x.1
    let αt : ℝ × ℝ → E := fun x ↦ deriv (fun t ↦ α (x.1, t)) x.2
    deriv (fun s ↦ αt (s, p.2)) p.1 + S.christoffel q (α p) (αs p) (αt p) =
      deriv (fun t ↦ αs (p.1, t)) p.2 + S.christoffel q (α p) (αt p) (αs p) := by
  have hsym_Γ : S.christoffel q (α p) (deriv (fun s ↦ α (s, p.2)) p.1)
      (deriv (fun t ↦ α (p.1, t)) p.2) =
      S.christoffel q (α p) (deriv (fun t ↦ α (p.1, t)) p.2)
        (deriv (fun s ↦ α (s, p.2)) p.1) := S.christoffel_symm _ _
  have hschwarz : fderiv ℝ (fderiv ℝ α) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ α) p (0, 1) (1, 0) :=
    (hα.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hα_d : DifferentiableAt ℝ (fderiv ℝ α) p :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hα_ev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ α x :=
    (hα.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hts : deriv (fun s ↦ deriv (fun t ↦ α (s, t)) p.2) p.1 =
      fderiv ℝ (fderiv ℝ α) p (1, 0) (0, 1) := by
    have hEq : (fun s ↦ deriv (fun t ↦ α (s, t)) p.2) =ᶠ[𝓝 p.1]
        fun s ↦ fderiv ℝ α (s, p.2) (0, 1) := by
      have hc : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
      filter_upwards [hc.eventually hα_ev] with s hs
      have hpair : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0, 1) : ℝ × ℝ) p.2 :=
        (hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2)
      exact (hs.hasFDerivAt.comp_hasDerivAt p.2 hpair).deriv
    rw [hEq.deriv_eq]
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1, 0) : ℝ × ℝ) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have ha := (ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp p hα_d.hasFDerivAt
    exact (ha.comp_hasDerivAt p.1 hpair).deriv
  have hst : deriv (fun t ↦ deriv (fun s ↦ α (s, t)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ α) p (0, 1) (1, 0) := by
    have hEq : (fun t ↦ deriv (fun s ↦ α (s, t)) p.1) =ᶠ[𝓝 p.2]
        fun t ↦ fderiv ℝ α (p.1, t) (1, 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (p.1, t)) p.2 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually hα_ev] with t ht
      have hpair : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
      exact (ht.hasFDerivAt.comp_hasDerivAt p.1 hpair).deriv
    rw [hEq.deriv_eq]
    have hpair : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have ha := (ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp p hα_d.hasFDerivAt
    exact (ha.comp_hasDerivAt p.2 hpair).deriv
  dsimp only
  rw [hts, hst, hschwarz, hsym_Γ]

/-- **Coordinate curvature commutator for 2-parameter variations:** for `C^2` maps
`α, V : ℝ × ℝ → E` with `α p ∈ (extChartAt I q).target`,
`D_s (D_t V) - D_t (D_s V) = R_q(α p)(∂_s α, ∂_t α)(V p)`. -/
theorem coord_variation_comm [T2Space M] [I.Boundaryless] {q : M} {α V : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hα : ContDiffAt ℝ 2 α p) (hV : ContDiffAt ℝ 2 V p)
    (hmem : α p ∈ (extChartAt I q).target) :
    let αs : ℝ × ℝ → E := fun x ↦ deriv (fun s ↦ α (s, x.2)) x.1
    let αt : ℝ × ℝ → E := fun x ↦ deriv (fun t ↦ α (x.1, t)) x.2
    let DtV : ℝ × ℝ → E := fun x ↦ deriv (fun t ↦ V (x.1, t)) x.2 +
      S.christoffel q (α x) (αt x) (V x)
    let DsV : ℝ × ℝ → E := fun x ↦ deriv (fun s ↦ V (s, x.2)) x.1 +
      S.christoffel q (α x) (αs x) (V x)
    (deriv (fun s ↦ DtV (s, p.2)) p.1 + S.christoffel q (α p) (αs p) (DtV p)) -
      (deriv (fun t ↦ DsV (p.1, t)) p.2 + S.christoffel q (α p) (αt p) (DsV p)) =
      S.curvInCoord q (α p) (αs p) (αt p) (V p) := by
  have hopen := isOpen_extChartAt_target (I := I) q
  have hΓ_at : ContDiffAt ℝ ∞ (S.christoffel q) (α p) :=
    (S.contDiffOn_christoffel q).contDiffAt (hopen.mem_nhds hmem)
  have hΓ_d : DifferentiableAt ℝ (S.christoffel q) (α p) := hΓ_at.differentiableAt (by simp)
  have hα_d : DifferentiableAt ℝ α p := hα.differentiableAt (by simp)
  have hV_d : DifferentiableAt ℝ V p := hV.differentiableAt (by simp)
  have hα_d2 : DifferentiableAt ℝ (fderiv ℝ α) p :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hV_d2 : DifferentiableAt ℝ (fderiv ℝ V) p :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hschwarz_α : fderiv ℝ (fderiv ℝ α) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ α) p (0, 1) (1, 0) :=
    (hα.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hschwarz_V : fderiv ℝ (fderiv ℝ V) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ V) p (0, 1) (1, 0) :=
    (hV.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hα_ev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ α x :=
    (hα.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  have hV_ev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ V x :=
    (hV.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
  set αs0 : E := fderiv ℝ α p (1, 0)
  set αt0 : E := fderiv ℝ α p (0, 1)
  set Vs0 : E := fderiv ℝ V p (1, 0)
  set Vt0 : E := fderiv ℝ V p (0, 1)
  have hpair_s : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1, 0) : ℝ × ℝ) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hpair_t : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hαs_p : deriv (fun s ↦ α (s, p.2)) p.1 = αs0 :=
    (hα_d.hasFDerivAt.comp_hasDerivAt p.1 hpair_s).deriv
  have hαt_p : deriv (fun t ↦ α (p.1, t)) p.2 = αt0 :=
    (hα_d.hasFDerivAt.comp_hasDerivAt p.2 hpair_t).deriv
  have hVs_p : deriv (fun s ↦ V (s, p.2)) p.1 = Vs0 :=
    (hV_d.hasFDerivAt.comp_hasDerivAt p.1 hpair_s).deriv
  have hVt_p : deriv (fun t ↦ V (p.1, t)) p.2 = Vt0 :=
    (hV_d.hasFDerivAt.comp_hasDerivAt p.2 hpair_t).deriv
  -- Helper: differentiate `t ↦ S.christoffel q (β t) (A t) (B t)` via a finite basis of `E`
  -- (avoiding nested `E →L[ℝ] E →L[ℝ] E` operator-norm typeclass synthesis).
  let bas := Module.finBasis ℝ E
  have hΓ_bil_deriv : ∀ {β A B : ℝ → E} {t₀ : ℝ} {β' A' B' : E},
      β t₀ = α p → HasDerivAt β β' t₀ → HasDerivAt A A' t₀ → HasDerivAt B B' t₀ →
      HasDerivAt (fun r ↦ S.christoffel q (β r) (A r) (B r))
        (fderiv ℝ (fun z' ↦ S.christoffel q z' (A t₀) (B t₀)) (α p) β' +
          S.christoffel q (α p) A' (B t₀) + S.christoffel q (α p) (A t₀) B') t₀ := by
    intro β A B t₀ β' A' B' hβ0 hβ hA hB
    have hEq : (fun r ↦ S.christoffel q (β r) (A r) (B r)) =
        fun r ↦ ∑ i, ∑ j, (bas.repr (A r) i * bas.repr (B r) j) •
          S.christoffel q (β r) (bas i) (bas j) := by
      funext r
      conv_lhs => rw [← bas.sum_repr (A r), ← bas.sum_repr (B r)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
    rw [hEq]
    have hΓij_d (i j) : DifferentiableAt ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p) :=
      ((((S.contDiffOn_christoffel q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
        (contDiffOn_const (c :=
          bas j))).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hterm (i j) : HasDerivAt
        (fun r ↦ (bas.repr (A r) i * bas.repr (B r) j) • S.christoffel q (β r) (bas i) (bas j))
        ((bas.repr A' i * bas.repr (B t₀) j + bas.repr (A t₀) i * bas.repr B' j) •
            S.christoffel q (α p) (bas i) (bas j) +
          (bas.repr (A t₀) i * bas.repr (B t₀) j) •
            fderiv ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p) β') t₀ := by
      have hAi := (LinearMap.toContinuousLinearMap (bas.coord i)).hasFDerivAt.comp_hasDerivAt t₀ hA
      have hBj := (LinearMap.toContinuousLinearMap (bas.coord j)).hasFDerivAt.comp_hasDerivAt t₀ hB
      have hΓij : HasDerivAt (fun r ↦ S.christoffel q (β r) (bas i) (bas j))
          (fderiv ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p) β') t₀ := by
        have h1 := (hΓij_d i j).hasFDerivAt
        rw [← hβ0] at h1
        have h2 := h1.comp_hasDerivAt t₀ hβ
        rwa [hβ0] at h2
      exact ((hAi.mul hBj).smul hΓij).congr_deriv (by rw [hβ0, add_comm]; rfl)
    have hsum : HasDerivAt
        (fun r ↦ ∑ i, ∑ j, (bas.repr (A r) i * bas.repr (B r) j) •
          S.christoffel q (β r) (bas i) (bas j))
        (∑ i, ∑ j, ((bas.repr A' i * bas.repr (B t₀) j + bas.repr (A t₀) i * bas.repr B' j) •
            S.christoffel q (α p) (bas i) (bas j) +
          (bas.repr (A t₀) i * bas.repr (B t₀) j) •
            fderiv ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p) β')) t₀ :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
    refine hsum.congr_deriv ?_
    have hfd_sum : fderiv ℝ (fun z' ↦ S.christoffel q z' (A t₀) (B t₀)) (α p) β' =
        ∑ i, ∑ j, (bas.repr (A t₀) i * bas.repr (B t₀) j) •
          fderiv ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p) β' := by
      have hEq_z : (fun z' ↦ S.christoffel q z' (A t₀) (B t₀)) =
          fun z' ↦ ∑ i, ∑ j, (bas.repr (A t₀) i * bas.repr (B t₀) j) •
            S.christoffel q z' (bas i) (bas j) := by
        funext z'
        conv_lhs => rw [← bas.sum_repr (A t₀), ← bas.sum_repr (B t₀)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm]
      rw [hEq_z]
      have hfd : HasFDerivAt
          (fun z' ↦ ∑ i, ∑ j, (bas.repr (A t₀) i * bas.repr (B t₀) j) •
            S.christoffel q z' (bas i) (bas j))
          (∑ i, ∑ j, (bas.repr (A t₀) i * bas.repr (B t₀) j) •
            fderiv ℝ (fun z' ↦ S.christoffel q z' (bas i) (bas j)) (α p)) (α p) :=
        HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
          (hΓij_d i j).hasFDerivAt.const_smul _
      rw [hfd.fderiv]
      simp [sum_apply, smul_apply]
    have hbil_sum (u v : E) : S.christoffel q (α p) u v =
        ∑ i, ∑ j, (bas.repr u i * bas.repr v j) • S.christoffel q (α p) (bas i) (bas j) := by
      conv_lhs => rw [← bas.sum_repr u, ← bas.sum_repr v]
      simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
    rw [hfd_sum, hbil_sum A' (B t₀), hbil_sum (A t₀) B']
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_smul]
    abel
  -- Derivative of `s ↦ DtV (s, p.2)` at `p.1`.
  have hDtV_hd : HasDerivAt (fun s ↦ deriv (fun t ↦ V (s, t)) p.2 +
      S.christoffel q (α (s, p.2)) (deriv (fun t ↦ α (s, t)) p.2) (V (s, p.2)))
      (fderiv ℝ (fderiv ℝ V) p (1, 0) (0, 1) +
        (fderiv ℝ (fun z' ↦ S.christoffel q z' αt0 (V p)) (α p) αs0 +
          S.christoffel q (α p) (fderiv ℝ (fderiv ℝ α) p (1, 0) (0, 1)) (V p) +
          S.christoffel q (α p) αt0 Vs0)) p.1 := by
    have hVts : HasDerivAt (fun s ↦ deriv (fun t ↦ V (s, t)) p.2)
        (fderiv ℝ (fderiv ℝ V) p (1, 0) (0, 1)) p.1 := by
      have hEq : (fun s ↦ deriv (fun t ↦ V (s, t)) p.2) =ᶠ[𝓝 p.1]
          fun s ↦ fderiv ℝ V (s, p.2) (0, 1) := by
        have hc : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 :=
          continuousAt_id.prodMk continuousAt_const
        filter_upwards [hc.eventually hV_ev] with s hs
        have hp : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0, 1) : ℝ × ℝ) p.2 :=
          (hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2)
        exact (hs.hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
      have h2 := ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp p
        hV_d2.hasFDerivAt).comp_hasDerivAt p.1 hpair_s
      exact h2.congr_of_eventuallyEq hEq
    have hαts : HasDerivAt (fun s ↦ deriv (fun t ↦ α (s, t)) p.2)
        (fderiv ℝ (fderiv ℝ α) p (1, 0) (0, 1)) p.1 := by
      have hEq : (fun s ↦ deriv (fun t ↦ α (s, t)) p.2) =ᶠ[𝓝 p.1]
          fun s ↦ fderiv ℝ α (s, p.2) (0, 1) := by
        have hc : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 :=
          continuousAt_id.prodMk continuousAt_const
        filter_upwards [hc.eventually hα_ev] with s hs
        have hp : HasDerivAt (fun t : ℝ ↦ (s, t)) ((0, 1) : ℝ × ℝ) p.2 :=
          (hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2)
        exact (hs.hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
      have h2 := ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp p
        hα_d2.hasFDerivAt).comp_hasDerivAt p.1 hpair_s
      exact h2.congr_of_eventuallyEq hEq
    have hαs_hd : HasDerivAt (fun s ↦ α (s, p.2)) αs0 p.1 :=
      hα_d.hasFDerivAt.comp_hasDerivAt p.1 hpair_s
    have hVs_hd : HasDerivAt (fun s ↦ V (s, p.2)) Vs0 p.1 :=
      hV_d.hasFDerivAt.comp_hasDerivAt p.1 hpair_s
    have hprod2 := hΓ_bil_deriv rfl hαs_hd hαts hVs_hd
    rw [hαt_p] at hprod2
    exact hVts.add hprod2
  -- Derivative of `t ↦ DsV (p.1, t)` at `p.2`.
  have hDsV_hd : HasDerivAt (fun t ↦ deriv (fun s ↦ V (s, t)) p.1 +
      S.christoffel q (α (p.1, t)) (deriv (fun s ↦ α (s, t)) p.1) (V (p.1, t)))
      (fderiv ℝ (fderiv ℝ V) p (0, 1) (1, 0) +
        (fderiv ℝ (fun z' ↦ S.christoffel q z' αs0 (V p)) (α p) αt0 +
          S.christoffel q (α p) (fderiv ℝ (fderiv ℝ α) p (0, 1) (1, 0)) (V p) +
          S.christoffel q (α p) αs0 Vt0)) p.2 := by
    have hVst : HasDerivAt (fun t ↦ deriv (fun s ↦ V (s, t)) p.1)
        (fderiv ℝ (fderiv ℝ V) p (0, 1) (1, 0)) p.2 := by
      have hEq : (fun t ↦ deriv (fun s ↦ V (s, t)) p.1) =ᶠ[𝓝 p.2]
          fun t ↦ fderiv ℝ V (p.1, t) (1, 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (p.1, t)) p.2 :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hc.eventually hV_ev] with t ht
        have hp : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
        exact (ht.hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
      have h2 := ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp p
        hV_d2.hasFDerivAt).comp_hasDerivAt p.2 hpair_t
      exact h2.congr_of_eventuallyEq hEq
    have hαst : HasDerivAt (fun t ↦ deriv (fun s ↦ α (s, t)) p.1)
        (fderiv ℝ (fderiv ℝ α) p (0, 1) (1, 0)) p.2 := by
      have hEq : (fun t ↦ deriv (fun s ↦ α (s, t)) p.1) =ᶠ[𝓝 p.2]
          fun t ↦ fderiv ℝ α (p.1, t) (1, 0) := by
        have hc : ContinuousAt (fun t : ℝ ↦ (p.1, t)) p.2 :=
          continuousAt_const.prodMk continuousAt_id
        filter_upwards [hc.eventually hα_ev] with t ht
        have hp : HasDerivAt (fun s : ℝ ↦ (s, t)) ((1, 0) : ℝ × ℝ) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 t)
        exact (ht.hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
      have h2 := ((ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp p
        hα_d2.hasFDerivAt).comp_hasDerivAt p.2 hpair_t
      exact h2.congr_of_eventuallyEq hEq
    have hαt_hd : HasDerivAt (fun t ↦ α (p.1, t)) αt0 p.2 :=
      hα_d.hasFDerivAt.comp_hasDerivAt p.2 hpair_t
    have hVt_hd : HasDerivAt (fun t ↦ V (p.1, t)) Vt0 p.2 :=
      hV_d.hasFDerivAt.comp_hasDerivAt p.2 hpair_t
    have hprod2 := hΓ_bil_deriv rfl hαt_hd hαst hVt_hd
    rw [hαs_p] at hprod2
    exact hVst.add hprod2
  dsimp only
  rw [hDtV_hd.deriv, hDsV_hd.deriv, hαs_p, hαt_p, hVs_p, hVt_p, hschwarz_α, hschwarz_V]
  simp only [curvInCoord, map_add]
  abel

/-! ### Global parallel transport along smooth curves on compact intervals -/

/-- Parallel transport inside a single chart interval `[a, b]` using
`ODE.existsUnique_hasDerivAt_eq_continuousLinearMap`. -/
private lemma exists_parallel_transport_chart [T2Space M] [I.Boundaryless] {q : M} {γ : ℝ → M}
    {a b : ℝ} (hab : a < b) (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hγ_src : ∀ t ∈ Icc a b, γ t ∈ (chartAt H q).source)
    (v₀ : TangentSpace I (γ a)) :
    ∃ V : (t : ℝ) → TangentSpace I (γ t),
      V a = v₀ ∧ S.HasCovDerivAlong γ V (fun _ ↦ 0) (Icc a b) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set φ := extChartAt I q
  set e := trivializationAt E (TangentSpace I) q
  set α : ℝ → E := φ ∘ γ
  have hα_sm : ContDiffOn ℝ ∞ α (Icc a b) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ α (Icc a b) := fun t ht ↦
      (contMDiffAt_extChartAt' (hγ_src t ht)).comp_contMDiffWithinAt t (hγ_sm t ht)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hα_target : ∀ t ∈ Icc a b, α t ∈ φ.target := fun t ht ↦
    φ.map_source (by simpa [φ, extChartAt_source] using hγ_src t ht)
  let cl : ℝ → ℝ := fun t ↦ projIcc a b hab.le t
  have hcl_cont : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl_mem (t : ℝ) : cl t ∈ Icc a b := (projIcc a b hab.le t).2
  let B : ℝ → E →L[ℝ] E := fun t ↦ -S.christoffel q (α (cl t)) (derivWithin α (Icc a b) (cl t))
  have hB_cont : Continuous B := by
    have hα'_cont : ContinuousOn (derivWithin α (Icc a b)) (Icc a b) :=
      (hα_sm.derivWithin (m := 1) (uniqueDiffOn_Icc hab) (by simp)).continuousOn
    have hΓ_cont : ContinuousOn (S.christoffel q) φ.target :=
      (S.contDiffOn_christoffel q).continuousOn
    have hΓα : Continuous (fun t ↦ S.christoffel q (α (cl t))) :=
      hΓ_cont.comp_continuous (hα_sm.continuousOn.comp_continuous hcl_cont hcl_mem)
        (fun t ↦ hα_target (cl t) (hcl_mem t))
    have hα'c : Continuous (fun t ↦ derivWithin α (Icc a b) (cl t)) :=
      hα'_cont.comp_continuous hcl_cont hcl_mem
    exact (hΓα.clm_apply hα'c).neg
  set v₀q : E := e.continuousLinearMapAt ℝ (γ a) v₀
  obtain ⟨Vq, ⟨hVq_a, hVq_ode⟩, -⟩ :=
    ODE.existsUnique_hasDerivAt_eq_continuousLinearMap B a v₀q hB_cont
  let V : (t : ℝ) → TangentSpace I (γ t) := fun t ↦ e.symmL ℝ (γ t) (Vq t)
  have hbase (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet] using hγ_src t ht
  have hV_a : V a = v₀ := by
    simp only [V, hVq_a, v₀q, Trivialization.symmL_apply e (hbase a ⟨le_rfl, hab.le⟩),
      e.continuousLinearMapAt_apply_of_mem ℝ (hbase a ⟨le_rfl, hab.le⟩)]
    exact e.symm_apply_apply_mk (hbase a ⟨le_rfl, hab.le⟩) v₀
  refine ⟨V, hV_a, (S.hasCovDerivAlong_iff_coord (uniqueDiffOn_Icc hab) hγ_src).mpr ?_⟩
  refine ⟨fun t ht ↦ hα_sm.differentiableOn (by simp) t ht, fun t ht ↦ ?_⟩
  have hEq : EqOn (fun r ↦ e.continuousLinearMapAt ℝ (γ r) (V r)) Vq (Icc a b) := fun r hr ↦ by
    simp only [V, Trivialization.symmL_apply e (hbase r hr),
      e.continuousLinearMapAt_apply_of_mem ℝ (hbase r hr), e.apply_mk_symm (hbase r hr)]
  have hcl_t : cl t = t := by simp [cl, projIcc_of_mem hab.le ht]
  have hd := (hVq_ode t).hasDerivWithinAt (s := Icc a b)
  simp only [B, hcl_t, neg_apply] at hd
  have h0 : e.continuousLinearMapAt ℝ (γ t) (0 : TangentSpace I (γ t)) -
      S.christoffel q (α t) (derivWithin α (Icc a b) t) (e.continuousLinearMapAt ℝ (γ t) (V t)) =
      -S.christoffel q (α t) (derivWithin α (Icc a b) t) (Vq t) := by
    have hEq_t : e.continuousLinearMapAt ℝ (γ t) (V t) = Vq t := hEq ht
    rw [map_zero, zero_sub, hEq_t]
  rw [h0]
  exact hd.congr hEq (hEq ht)

/-- **Global parallel transport along a `C^∞` curve on `[a, b]`.** For any smooth curve `γ` on
`[a, b]` (`a < b`) and initial vector `v₀ ∈ T_{γ a} M`, there exists a parallel vector field `V`
along `γ` on `[a, b]` with `V a = v₀`. -/
theorem exists_parallel_transport [T2Space M] [I.Boundaryless] {γ : ℝ → M} {a b : ℝ}
    (hab : a < b) (hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (v₀ : TangentSpace I (γ a)) :
    ∃ V : (t : ℝ) → TangentSpace I (γ t),
      V a = v₀ ∧ S.HasCovDerivAlong γ V (fun _ ↦ 0) (Icc a b) := by
  have hopen_cov : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ r ∈ Icc a b, |r - t| < δ →
      γ r ∈ (chartAt H (γ t)).source := by
    intro t ht
    have hcont : ContinuousWithinAt γ (Icc a b) t := hγ_sm.continuousOn t ht
    have hmem : γ ⁻¹' (chartAt H (γ t)).source ∈ 𝓝[Icc a b] t :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds H (γ t))
    obtain ⟨U, hUopen, htU, hUsub⟩ := mem_nhdsWithin.mp hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen t htU
    exact ⟨δ, hδ, fun r hr hdist ↦ hUsub ⟨hball (by simpa [Real.dist_eq] using hdist), hr⟩⟩
  let U : (t : Icc a b) → Set ℝ := fun t ↦
    {r : ℝ | |r - t.1| < (hopen_cov t.1 t.2).choose}
  have hU_open (t : Icc a b) : IsOpen (U t) :=
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have hU_cov : Icc a b ⊆ ⋃ t : Icc a b, U t := fun r hr ↦
    mem_iUnion.mpr ⟨⟨r, hr⟩, by
      simp only [U, mem_ofPred_eq, sub_self, abs_zero]
      exact (hopen_cov r hr).choose_spec.1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU_open hU_cov
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (sub_pos.mpr hab) hδ]
  let pt (k : ℕ) : ℝ := if k = 0 then a else a + (k : ℝ) * ((b - a) / N)
  have hpt_val (k : ℕ) : pt k = a + (k : ℝ) * ((b - a) / N) := by
    by_cases hk : k = 0 <;> simp [pt, hk]
  have hpt0 : pt 0 = a := rfl
  have hptN : pt N = b := by
    rw [hpt_val N]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    field_simp [hNne]
    ring
  have hstep : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hNpos)
  have hstep_lt : (b - a) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have h1 := (div_lt_iff₀ hδ).mp hN
    linarith
  have hpt_mono : ∀ {i j : ℕ}, i ≤ j → pt i ≤ pt j := fun hij ↦ by
    rw [hpt_val, hpt_val]; gcongr
  have hpt_lt : ∀ k : ℕ, pt k < pt (k + 1) := fun k ↦ by
    rw [hpt_val, hpt_val]; push_cast; linarith
  have hpt_mem : ∀ k ≤ N, pt k ∈ Icc a b := fun k hk ↦
    ⟨hpt0 ▸ hpt_mono (Nat.zero_le k), hptN ▸ hpt_mono hk⟩
  have hstep_ex : ∀ k < N, ∀ (w : TangentSpace I (γ (pt k))),
      ∃ W : (t : ℝ) → TangentSpace I (γ t),
        W (pt k) = w ∧ S.HasCovDerivAlong γ W (fun _ ↦ 0) (Icc (pt k) (pt (k + 1))) := by
    intro k hk w
    obtain ⟨t₀, ht₀⟩ := hleb (pt k) (hpt_mem k hk.le)
    have hsrc : ∀ r ∈ Icc (pt k) (pt (k + 1)), γ r ∈ (chartAt H (γ t₀.1)).source := by
      intro r hr
      have hr_ball : r ∈ Metric.ball (pt k) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        have hlen : pt (k + 1) - pt k = (b - a) / N := by rw [hpt_val, hpt_val]; push_cast; ring
        linarith [hr.2]
      have hr_U : r ∈ U t₀ := ht₀ hr_ball
      exact (hopen_cov t₀.1 t₀.2).choose_spec.2 r
        ⟨(hpt_mem k hk.le).1.trans hr.1, hr.2.trans (hpt_mem (k + 1) hk).2⟩ hr_U
    exact S.exists_parallel_transport_chart (hpt_lt k)
      (hγ_sm.mono (Icc_subset_Icc (hpt_mem k hk.le).1 (hpt_mem (k + 1) hk).2)) hsrc w
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ V : (t : ℝ) → TangentSpace I (γ t),
        V a = v₀ ∧ S.HasCovDerivAlong γ V (fun _ ↦ 0) (Icc a (pt k)) := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · exact hstep_ex 0 hkN v₀
      · obtain ⟨V₁, hV₁a, hV₁cov⟩ := ih hkpos (Nat.le_of_succ_le hkN)
        obtain ⟨V₂, hV₂k, hV₂cov⟩ := hstep_ex k hkN (V₁ (pt k))
        let V : (t : ℝ) → TangentSpace I (γ t) := fun t ↦ if t ≤ pt k then V₁ t else V₂ t
        have hV_a : V a = v₀ := by
          have ha : a ≤ pt k := hpt0 ▸ hpt_mono (Nat.zero_le k)
          simp [V, ha, hV₁a]
        have hV_Icc1 : ∀ r ∈ Icc a (pt k), V r = V₁ r := fun r hr ↦ by simp [V, hr.2]
        have hV_Icc2 : ∀ r ∈ Icc (pt k) (pt (k + 1)), V r = V₂ r := fun r hr ↦ by
          rcases eq_or_lt_of_le hr.1 with rfl | hlt
          · simp [V, hV₂k]
          · simp [V, not_le.mpr hlt]
        refine ⟨V, hV_a, hγ_sm.mono (Icc_subset_Icc le_rfl (hpt_mem (k + 1) hkN).2)
            |>.mdifferentiableOn (by simp), fun t ht W hW ↦ ?_⟩
        have hu1 : Icc a (pt (k + 1)) = Icc a (pt k) ∪ Icc (pt k) (pt (k + 1)) :=
          (Icc_union_Icc_eq_Icc (hpt0 ▸ hpt_mono (Nat.zero_le k)) (hpt_lt k).le).symm
        have hd_on_1 (ht1 : t ∈ Icc a (pt k)) :
            HasDerivWithinAt (fun u ↦ S.g (γ u) (V u) (W (γ u)))
              (S.g (γ t) (0 : TangentSpace I (γ t)) (W (γ t)) +
                S.g (γ t) (V t) (S.connection W (γ t)
                  (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a (pt (k + 1))) t (1 : ℝ))))
              (Icc a (pt k)) t := by
          have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a (pt k)) t =
              mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a (pt (k + 1))) t :=
            (hγ_sm.mono (Icc_subset_Icc le_rfl (hpt_mem (k + 1) hkN).2)
              |>.mdifferentiableOn (by simp) t ⟨ht1.1,
                ht1.2.trans (hpt_lt k).le⟩).mfderivWithin_mono
              ((uniqueDiffOn_Icc (hpt0 ▸ by
                have :=
                  hpt_lt 0; exact lt_of_lt_of_le this (hpt_mono hkpos)) t ht1).uniqueMDiffWithinAt)
              (Icc_subset_Icc le_rfl (hpt_lt k).le)
          have h1 := hV₁cov.hasDerivWithinAt_g t ht1 W hW
          rw [hmf] at h1
          have hEq : EqOn (fun u ↦ S.g (γ u) (V u) (W (γ u)))
              (fun u ↦ S.g (γ u) (V₁ u) (W (γ u))) (Icc a (pt k)) :=
            fun u hu ↦ by dsimp only; rw [hV_Icc1 u hu]
          rw [hV_Icc1 t ht1]
          exact h1.congr hEq (hEq ht1)
        have hd_on_2 (ht2 : t ∈ Icc (pt k) (pt (k + 1))) :
            HasDerivWithinAt (fun u ↦ S.g (γ u) (V u) (W (γ u)))
              (S.g (γ t) (0 : TangentSpace I (γ t)) (W (γ t)) +
                S.g (γ t) (V t) (S.connection W (γ t)
                  (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a (pt (k + 1))) t (1 : ℝ))))
              (Icc (pt k) (pt (k + 1))) t := by
          have hmf : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (pt k) (pt (k + 1))) t =
              mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a (pt (k + 1))) t :=
            (hγ_sm.mono (Icc_subset_Icc le_rfl (hpt_mem (k + 1) hkN).2)
              |>.mdifferentiableOn (by simp) t
              ⟨(hpt0 ▸ hpt_mono (Nat.zero_le k)).trans ht2.1, ht2.2⟩).mfderivWithin_mono
              ((uniqueDiffOn_Icc (hpt_lt k) t ht2).uniqueMDiffWithinAt)
              (Icc_subset_Icc (hpt0 ▸ hpt_mono (Nat.zero_le k)) le_rfl)
          have h2 := hV₂cov.hasDerivWithinAt_g t ht2 W hW
          rw [hmf] at h2
          have hEq : EqOn (fun u ↦ S.g (γ u) (V u) (W (γ u)))
              (fun u ↦ S.g (γ u) (V₂ u) (W (γ u))) (Icc (pt k) (pt (k + 1))) :=
            fun u hu ↦ by dsimp only; rw [hV_Icc2 u hu]
          rw [hV_Icc2 t ht2]
          exact h2.congr hEq (hEq ht2)
        rcases lt_trichotomy t (pt k) with hlt | rfl | hgt
        · have h1 := hd_on_1 ⟨ht.1, hlt.le⟩
          have hnhds : Icc a (pt k) ∈ 𝓝[Icc a (pt (k + 1))] t := by
            refine mem_of_superset (inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Iio_mem_nhds hlt))) fun u ⟨hu, hult⟩ ↦ ⟨hu.1, hult.le⟩
          exact h1.mono_of_mem_nhdsWithin hnhds
        · have hu := (hd_on_1 ⟨ht.1, le_rfl⟩).union (hd_on_2 ⟨le_rfl, ht.2⟩)
          rwa [← hu1] at hu
        · have h2 := hd_on_2 ⟨hgt.le, ht.2⟩
          have hnhds : Icc (pt k) (pt (k + 1)) ∈ 𝓝[Icc a (pt (k + 1))] t := by
            refine mem_of_superset (inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))) fun u ⟨hu, hugt⟩ ↦ ⟨hugt.le, hu.2⟩
          exact h2.mono_of_mem_nhdsWithin hnhds
  obtain ⟨V, hVa, hVcov⟩ := hind N hNpos le_rfl
  exact ⟨V, hVa, hptN ▸ hVcov⟩

/-- **Parallel transport preserves the Lorentzian metric `S.g`.** If `V` and `W` are parallel along
`γ` on `[a, b]` (`a < b`), then `g(V t, W t) = g(V a, W a)` for all `t ∈ [a, b]`. -/
theorem g_const_of_parallel [I.Boundaryless] {γ : ℝ → M}
    {V W : (t : ℝ) → TangentSpace I (γ t)} {a b : ℝ} (hab : a < b)
    (hV : S.HasCovDerivAlong γ V (fun _ ↦ 0) (Icc a b))
    (hW : S.HasCovDerivAlong γ W (fun _ ↦ 0) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    S.g (γ t) (V t) (W t) = S.g (γ a) (V a) (W a) := by
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt (fun u ↦ S.g (γ u) (V u) (W u)) 0 (Icc a b) r := by
    intro r hr
    simpa using S.hasDerivWithinAt_g_of_hasCovDerivAlong (uniqueDiffOn_Icc hab) hV hW hr
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hd r hr).differentiableWithinAt)
    (fun r hr ↦ by
      have hf := (hd r hr).hasFDerivWithinAt
      rw [hf.fderivWithin (uniqueDiffOn_Icc hab r hr)]
      ext; simp)
    ht ⟨le_rfl, hab.le⟩

end Spacetime

end Lorentzian
