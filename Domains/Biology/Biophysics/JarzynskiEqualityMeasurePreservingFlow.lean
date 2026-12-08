/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Analysis.ODE.SmoothDependence
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Liouville's theorem for switched Hamiltonian flows

The phase space, Hamiltonian vector field, flow condition and standing hypotheses describe a
jointly `C²` Hamiltonian, positive inverse temperature and switching time, trajectories solving
the switched system from their initial points, surjective time slices, and integrable endpoint
Boltzmann factors. The theorem proves volume preservation at every time in the switching interval.

Symmetry of second derivatives gives zero coordinate divergence. A smooth time change
`s ↦ t_s · smoothTransition s`, constant outside `[0, 1]` and mapping `[0, 1]` onto the switching
interval `[0, t_s]`, gives global autonomous solution families after adding a time coordinate.
Smooth dependence supplies the variational equation, and Jacobi's formula gives
determinant one. Backward uniqueness gives injectivity; surjectivity and the Haar
change-of-variables formula then give volume preservation.

Sources: C. Jarzynski, "Nonequilibrium equality for free energy differences", Phys. Rev. Lett.
78 (1997) 2690–2693, Eqs. (2a), (3) and the isolated-system argument (arXiv:cond-mat/9610209).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

open MeasureTheory

variable {d : ℕ}

/-- The phase space `ℝ^d × ℝ^d` of positions `q` and momenta `p`. -/
abbrev PhaseSpace (d : ℕ) : Type := (Fin d → ℝ) × (Fin d → ℝ)

/-- The Hamiltonian vector field `(∂_p H_λ, -∂_q H_λ)` at `λ = t / t_s`, for the switching time
`t_s`. -/
noncomputable def hamiltonianField (H : ℝ → PhaseSpace d → ℝ) (ts t : ℝ) (z : PhaseSpace d) :
    PhaseSpace d :=
  (fun i => fderiv ℝ (fun p => H (t / ts) (z.1, p)) z.2 (Pi.single i 1),
    fun i => -fderiv ℝ (fun q => H (t / ts) (q, z.2)) z.1 (Pi.single i 1))

/-- `φ` is a flow of the switched Hamiltonian system on `[0, t_s]`: for every `z₀`,
`t ↦ φ t z₀` solves `ż = X_t(z)` on `[0, t_s]` with `φ 0 z₀ = z₀`, and every point at every
time `t ∈ [0, t_s]` is reached by such a trajectory. -/
def IsFlow (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ) (φ : ℝ → PhaseSpace d → PhaseSpace d) : Prop :=
  (∀ z₀, φ 0 z₀ = z₀ ∧ ∀ t ∈ Set.Icc 0 ts,
    HasDerivWithinAt (fun s => φ s z₀) (hamiltonianField H ts t (φ t z₀)) (Set.Icc 0 ts) t) ∧
  ∀ t ∈ Set.Icc 0 ts, Function.Surjective (φ t)

/-- The standing hypotheses: `(λ, z) ↦ H_λ(z)` is `C²`, `β > 0`, `t_s > 0`, `φ` is a flow of
the switched Hamiltonian system on `[0, t_s]` (`IsFlow`), and `e^{-β H_0}` and `e^{-β H_1}` are
integrable. -/
structure Hypotheses (H : ℝ → PhaseSpace d → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) : Prop where
  contDiff : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)
  β_pos : 0 < β
  ts_pos : 0 < ts
  isFlow : IsFlow H ts φ
  integrable_zero : Integrable (fun z => Real.exp (-β * H 0 z))
  integrable_one : Integrable (fun z => Real.exp (-β * H 1 z))

private noncomputable def canonicalField (d : ℕ) :
    (PhaseSpace d →L[ℝ] ℝ) →L[ℝ] PhaseSpace d :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (0, Pi.single i 1)).prod
    (ContinuousLinearMap.pi fun i => -ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0))

private lemma hamiltonianField_eq {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts t : ℝ)
    (hH : Differentiable ℝ (H (t / ts))) :
    hamiltonianField H ts t = fun z => canonicalField d (fderiv ℝ (H (t / ts)) z) := by
  funext z
  apply Prod.ext <;> funext i
  · have hp := (hH z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    simpa [hamiltonianField, canonicalField, Function.comp_def] using
      congrArg (fun L => L (Pi.single i 1)) hp.fderiv
  · have hq := (hH z).hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1))
    simpa [hamiltonianField, canonicalField, Function.comp_def] using
      congrArg (fun L => -L (Pi.single i 1)) hq.fderiv

private lemma hamiltonianField_contDiff {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) :
    ContDiff ℝ 1 (fun x : ℝ × PhaseSpace d => hamiltonianField H ts x.1 x.2) := by
  have hD : ContDiff ℝ 1 (fun x : ℝ × PhaseSpace d =>
      fderiv ℝ (H (x.1 / ts)) x.2) :=
    (hH.comp ((contDiff_fst.fst.div_const ts).prodMk contDiff_snd)).fderiv
      contDiff_snd (by norm_num)
  have heq : (fun x : ℝ × PhaseSpace d => hamiltonianField H ts x.1 x.2) =
      fun x => canonicalField d (fderiv ℝ (H (x.1 / ts)) x.2) := by
    funext x
    exact congrFun (hamiltonianField_eq H ts x.1
      ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)) x.2
  rw [heq]
  exact (canonicalField d).contDiff.comp hD

private lemma hamiltonianField_divergence {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts t : ℝ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (z : PhaseSpace d) :
    (∑ i : Fin d, (fderiv ℝ (hamiltonianField H ts t) z (Pi.single i 1, 0)).1 i) +
      (∑ i : Fin d, (fderiv ℝ (hamiltonianField H ts t) z (0, Pi.single i 1)).2 i) = 0 := by
  have hslice : ContDiff ℝ 2 (H (t / ts)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have hD : Differentiable ℝ (fderiv ℝ (H (t / ts))) :=
    (hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ (H (t / ts)) z :=
    hslice.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hamiltonianField_eq H ts t (hslice.differentiable two_ne_zero)]
  have hderiv := (canonicalField d).hasFDerivAt.comp z (hD z).hasFDerivAt
  simp only [Function.comp_def] at hderiv
  rw [hderiv.fderiv]
  change (∑ i : Fin d, fderiv ℝ (fderiv ℝ (H (t / ts))) z
      (Pi.single i 1, 0) (0, Pi.single i 1)) +
    (∑ i : Fin d, -fderiv ℝ (fderiv ℝ (H (t / ts))) z
      (0, Pi.single i 1) (Pi.single i 1, 0)) = 0
  simp_rw [hsymm (Pi.single _ 1, 0) (0, Pi.single _ 1), Finset.sum_neg_distrib]
  exact add_neg_cancel _

private noncomputable def clock (ts s : ℝ) : ℝ := ts * Real.smoothTransition s

private lemma clock_mem (ts : ℝ) (hts : 0 < ts) (s : ℝ) :
    clock ts s ∈ Set.Icc 0 ts :=
  ⟨mul_nonneg hts.le (Real.smoothTransition.nonneg s),
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one s) hts.le).trans_eq
      (mul_one ts)⟩

private lemma clock_contDiff (ts : ℝ) : ContDiff ℝ 2 (clock ts) :=
  contDiff_const.mul Real.smoothTransition.contDiff

private noncomputable def liftedField {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (y : ℝ × PhaseSpace d) : ℝ × PhaseSpace d :=
  (1, deriv (clock ts) y.1 • hamiltonianField H ts (clock ts y.1) y.2)

private lemma liftedField_contDiff {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) :
    ContDiff ℝ 1 (liftedField H ts) := by
  exact contDiff_const.prodMk
    (((clock_contDiff ts).deriv').comp contDiff_fst |>.smul
      ((hamiltonianField_contDiff H ts hH).comp
        (((clock_contDiff ts).of_le (by norm_num)).comp contDiff_fst |>.prodMk contDiff_snd)))

private noncomputable def liftedFlow {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (q : ℝ × (ℝ × PhaseSpace d)) : ℝ × PhaseSpace d :=
  (q.1 + q.2.1, φ (clock ts (q.1 + q.2.1))
    (Function.surjInv (hf.2 (clock ts q.2.1) (clock_mem ts hts q.2.1)) q.2.2))

private lemma liftedFlow_initial {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (y : ℝ × PhaseSpace d) : liftedFlow H ts φ hts hf (0, y) = y := by
  simp only [liftedFlow, zero_add]
  exact Prod.ext rfl (Function.rightInverse_surjInv (hf.2 _ (clock_mem ts hts y.1)) y.2)

private lemma liftedFlow_deriv {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (y : ℝ × PhaseSpace d) (s : ℝ) :
    HasDerivAt (fun r => liftedFlow H ts φ hts hf (r, y))
      (liftedField H ts (liftedFlow H ts φ hts hf (s, y))) s := by
  let z := Function.surjInv (hf.2 _ (clock_mem ts hts y.1)) y.2
  have hc := ((clock_contDiff ts).differentiable two_ne_zero (s + y.1)).hasDerivAt
  have hd := ((hf.1 z).2 _ (clock_mem ts hts (s + y.1))).scomp_hasDerivAt s
    (hc.comp s ((hasDerivAt_id s).add_const y.1)) (fun r => clock_mem ts hts (r + y.1))
  simpa [liftedFlow, liftedField, z, Function.comp_def] using
    ((hasDerivAt_id s).add_const y.1).prodMk hd

private lemma liftedFlow_differentiable {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (y : ℝ × PhaseSpace d) :
    DifferentiableAt ℝ (fun w => liftedFlow H ts φ hts hf (s, w)) y := by
  exact (ODE.hasFDerivAt_solutions_initial
    (U := Set.univ) (U₀ := Set.univ) (J := Set.univ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ Set.ordConnected_univ
    (liftedField_contDiff H ts hH).contDiffOn (fun _ _ => Set.mem_univ _)
    (fun w _ => liftedFlow_initial H ts φ hts hf w)
    (fun w _ r _ => (liftedFlow_deriv H ts φ hts hf w r).hasDerivWithinAt)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ y)).differentiableAt

private lemma liftedFlow_slice {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (s : ℝ) (z : PhaseSpace d) :
    liftedFlow H ts φ hts hf (s, (0, z)) = (s, φ (clock ts s) z) := by
  have hi := Function.rightInverse_surjInv (hf.2 _ (clock_mem ts hts 0)) z
  have hi' : Function.surjInv (hf.2 _ (clock_mem ts hts 0)) z = z := by
    simpa only [clock, Real.smoothTransition.zero, mul_zero, (hf.1 _).1] using hi
  simp only [liftedFlow, add_zero]
  congr 1
  exact congrArg (φ (clock ts s)) hi'

private lemma flow_differentiable_clock {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (z : PhaseSpace d) : DifferentiableAt ℝ (φ (clock ts s)) z := by
  have hd := (liftedFlow_differentiable H ts φ hts hf hH s (0, z)).comp z
    (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_id)
  simpa only [Function.comp_def, liftedFlow_slice] using hd.snd

private lemma liftedFlow_fderiv_spatial {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (z v : PhaseSpace d) :
    fderiv ℝ (fun y => liftedFlow H ts φ hts hf (s, y)) (0, z) (0, v) =
      (0, fderiv ℝ (φ (clock ts s)) z v) := by
  have hd := (liftedFlow_differentiable H ts φ hts hf hH s (0, z)).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  have he : (fun w => liftedFlow H ts φ hts hf (s, (0, w))) =
      fun w => (s, φ (clock ts s) w) := funext (liftedFlow_slice H ts φ hts hf s)
  rw [Function.comp_def, he] at hd
  have hd' := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk
    (flow_differentiable_clock H ts φ hts hf hH s z).hasFDerivAt
  simpa using congrArg (fun L => L v) (hd.unique hd')

private lemma liftedField_fderiv_spatial {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (z v : PhaseSpace d) :
    fderiv ℝ (liftedField H ts) (s, z) (0, v) =
      (0, deriv (clock ts) s • fderiv ℝ (hamiltonianField H ts (clock ts s)) z v) := by
  have hd := (liftedField_contDiff H ts hH).differentiable one_ne_zero (s, z)
    |>.hasFDerivAt.comp z
      ((hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
  have hfield : HasFDerivAt (hamiltonianField H ts (clock ts s))
      (fderiv ℝ (hamiltonianField H ts (clock ts s)) z) z :=
    ((hamiltonianField_contDiff H ts hH).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero z |>.hasFDerivAt
  have hd' := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).prodMk
    (hfield.const_smul (deriv (clock ts) s))
  simpa [liftedField] using congrArg (fun L => L v) (hd.unique hd')

private lemma flow_variational_clock {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (z v : PhaseSpace d) :
    HasDerivAt (fun r => fderiv ℝ (φ (clock ts r)) z v)
      (deriv (clock ts) s • fderiv ℝ (hamiltonianField H ts (clock ts s))
        (φ (clock ts s) z) (fderiv ℝ (φ (clock ts s)) z v)) s := by
  have hd := ODE.hasDerivAt_fderiv_solutions_apply
    (U := Set.univ) (U₀ := Set.univ) (J := Set.univ) (t₀ := 0)
    isOpen_univ isOpen_univ isOpen_univ Set.ordConnected_univ
    (liftedField_contDiff H ts hH).contDiffOn (fun _ _ => Set.mem_univ _)
    (fun w _ => liftedFlow_initial H ts φ hts hf w)
    (fun w _ r _ => (liftedFlow_deriv H ts φ hts hf w r).hasDerivWithinAt)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ (0, z)) (0, v)
  simpa only [liftedFlow_fderiv_spatial H ts φ hts hf hH,
    liftedFlow_slice, liftedField_fderiv_spatial H ts hH, Function.comp_def,
    ContinuousLinearMap.coe_snd'] using
      (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d)).hasFDerivAt.comp_hasDerivAt s hd

private noncomputable def phaseBasis (d : ℕ) :
    Module.Basis (Fin d ⊕ Fin d) ℝ (PhaseSpace d) :=
  (Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d))

open scoped Matrix.Norms.Elementwise in
private lemma flow_det_clock {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (s : ℝ)
    (z : PhaseSpace d) : (fderiv ℝ (φ (clock ts s)) z).det = 1 := by
  let b := phaseBasis d
  let B (r : ℝ) := deriv (clock ts) r •
    fderiv ℝ (hamiltonianField H ts (clock ts r)) (φ (clock ts r) z)
  let A (r : ℝ) := LinearMap.toMatrix b b (B r).toLinearMap
  let Φ (r : ℝ) := LinearMap.toMatrix b b (fderiv ℝ (φ (clock ts r)) z).toLinearMap
  have hΦ (r : ℝ) : HasDerivAt Φ (A r * Φ r) r := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hd := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
      (flow_variational_clock H ts φ hts hf hH r z (b j))
    simpa only [Φ, A, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, B, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Function.comp_def] using hd
  have htrace (r : ℝ) : (A r).trace = 0 := by
    simp only [A, B, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b, phaseBasis,
      Fintype.sum_sum_type, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe, smul_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add,
      hamiltonianField_divergence H ts (clock ts r) hH (φ (clock ts r) z), mul_zero]
  have hd (r : ℝ) : deriv (fun u => (Φ u).det) r = 0 := by
    have hΦd : deriv Φ r = A r * Φ r := (hΦ r).deriv
    rw [Matrix.deriv_det_eq_trace_adjugate_mul Φ r (hΦ r).differentiableAt,
      hΦd, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.trace_smul, htrace, smul_zero]
  have hconst := is_const_of_deriv_eq_zero
    (fun r => DifferentiableAt.matrix_det
      (fun i j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hΦ r) i) j).differentiableAt)) hd s 0
  have hzero : φ (clock ts 0) = id := by
    funext w
    simpa only [clock, Real.smoothTransition.zero, mul_zero, id_eq] using (hf.1 w).1
  have h0 : Φ 0 = 1 := by simp [Φ, hzero]
  rw [h0, Matrix.det_one] at hconst
  simpa only [Φ, LinearMap.det_toMatrix, ContinuousLinearMap.det] using hconst

private lemma flow_jacobian {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hts : 0 < ts) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (t : ℝ)
    (ht : t ∈ Set.Icc 0 ts) (z : PhaseSpace d) :
    HasFDerivAt (φ t) (fderiv ℝ (φ t) z) z ∧ |(fderiv ℝ (φ t) z).det| = 1 := by
  have hmem : t ∈ Set.Icc (clock ts 0) (clock ts 1) := by simpa [clock] using ht
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc zero_le_one
    (clock_contDiff ts).continuous.continuousOn hmem
  rw [← hs]
  exact ⟨(flow_differentiable_clock H ts φ hts hf hH s z).hasFDerivAt,
    by rw [flow_det_clock H ts φ hts hf hH s z, abs_one]⟩

private lemma flow_injective {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (hf : IsFlow H ts φ)
    (hH : ContDiff ℝ 2 (fun x : ℝ × PhaseSpace d => H x.1 x.2)) (t : ℝ)
    (ht : t ∈ Set.Icc 0 ts) : Function.Injective (φ t) := by
  intro x y hxy
  have hx : ContinuousOn (fun s => φ s x) (Set.Icc 0 ts) :=
    HasDerivWithinAt.continuousOn (hf.1 x).2
  have hy : ContinuousOn (fun s => φ s y) (Set.Icc 0 ts) :=
    HasDerivWithinAt.continuousOn (hf.1 y).2
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let R := max Rx Ry
  have hxR (s : ℝ) (hs : s ∈ Set.Icc 0 ts) : φ s x ∈ Metric.closedBall 0 R := by
    simpa [R, Metric.mem_closedBall, dist_zero_right] using (hRx s hs).trans (le_max_left Rx Ry)
  have hyR (s : ℝ) (hs : s ∈ Set.Icc 0 ts) : φ s y ∈ Metric.closedBall 0 R := by
    simpa [R, Metric.mem_closedBall, dist_zero_right] using (hRy s hs).trans (le_max_right Rx Ry)
  have hfield := hamiltonianField_contDiff H ts hH
  have hD : Continuous (fun p : ℝ × PhaseSpace d =>
      fderiv ℝ (hamiltonianField H ts p.1) p.2) :=
    ((hfield.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv
      contDiff_snd (m := 1) (n := 0) (by simp)).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : PhaseSpace d) R)).exists_bound_of_continuousOn
      hD.continuousOn
  let K : NNReal := ⟨max M 0, le_max_right M 0⟩
  have hLip (s : ℝ) (hs : s ∈ Set.Icc 0 ts) :
      LipschitzOnWith K (hamiltonianField H ts s) (Metric.closedBall 0 R) := by
    apply Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fderiv ℝ (hamiltonianField H ts s))
    · intro z _
      exact ((hfield.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      exact (hM (s, z) ⟨hs, hz⟩).trans (le_max_left M 0)
    · exact convex_closedBall 0 R
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 ts := Set.Icc_subset_Icc_right ht.2
  have heq : Set.EqOn (fun s => φ s x) (fun s => φ s y) (Set.Icc 0 t) := by
    apply ODE_solution_unique_of_mem_Icc_left
      (v := hamiltonianField H ts) (s := fun _ => Metric.closedBall 0 R) (K := K)
    · exact fun s hs => hLip s (hsub (Set.Ioc_subset_Icc_self hs))
    · exact hx.mono hsub
    · intro s hs
      exact ((hf.1 x).2 s (hsub (Set.Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht.2⟩)
    · exact fun s hs => hxR s (hsub (Set.Ioc_subset_Icc_self hs))
    · exact hy.mono hsub
    · intro s hs
      exact ((hf.1 y).2 s (hsub (Set.Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht.2⟩)
    · exact fun s hs => hyR s (hsub (Set.Ioc_subset_Icc_self hs))
    · exact hxy
  simpa only [(hf.1 x).1, (hf.1 y).1] using heq ⟨le_rfl, ht.1⟩

/-- **Liouville's theorem** for the switched Hamiltonian flow (Jarzynski 1997, isolated case).
Under the standing hypotheses (`Hypotheses`: `H` is `C²`, `β > 0`, `t_s > 0`, `φ` a flow of the
switched Hamiltonian system on `[0, t_s]`, and integrable `e^{-β H_0}`, `e^{-β H_1}`), for every
`t ∈ [0, t_s]` the map `φ t` preserves Lebesgue measure on `ℝ^d × ℝ^d`.

Source: Jarzynski (1997), isolated-system argument. -/
public theorem measurePreserving_flow (H : ℝ → PhaseSpace d → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (h : Hypotheses H β ts φ) (t : ℝ)
    (ht : t ∈ Set.Icc 0 ts) :
    MeasurePreserving (φ t) volume volume
    := by
  let : (volume : Measure (PhaseSpace d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hJac := flow_jacobian H ts φ h.ts_pos h.isFlow h.contDiff t ht
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume
    MeasurableSet.univ.nullMeasurableSet
    (fun z _ => (hJac z).1.hasFDerivWithinAt)
    (flow_injective H ts φ h.isFlow h.contDiff t ht).injOn
  have himage : φ t '' Set.univ = Set.univ := by
    simpa only [Set.image_univ] using (h.isFlow.2 t ht).range_eq
  refine ⟨(continuous_iff_continuousAt.mpr fun z => (hJac z).1.continuousAt).measurable, ?_⟩
  simpa only [Measure.restrict_univ, (fun z => (hJac z).2),
    ENNReal.ofReal_one, withDensity_const, one_smul, himage] using hmap

end WantedExt.Biology.Biophysics.JarzynskiEqualityWanted
