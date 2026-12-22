/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateDamageControl
public import MathlibExt.MeasureTheory.Function.WeakLpConvergence

/-!
# Convergence of controls and states in the lactate–damage model

These predicates express the convergence used to identify the limit state before minimizing
any cost. Both weak control topologies test integrals against the corresponding dual space.
The four state components use different strong norms: in particular, the time-uniform lactate
norm is the dual of spatial `H¹`, not spatial `L²`.

## References

* G. Cavalleri and A. Miranville, arXiv:2503.17049v1, proof of Theorem 3.1, (3.5)–(3.8).
* G. Cavalleri, PhD thesis, Università di Pavia, §5.2.2, (5.2.12)–(5.2.25).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter
open scoped ENNReal Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH10On)
open MathlibExt.MeasureTheory (WeakL2Convergence WeakStarLInfConvergence)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder cSobolevNorm MemCSobolev)

variable {d : ℕ}

/-- The two control profiles of `LactateDamageControl.Model.IsWeakSolution`. -/
abbrev ControlProfiles (d : ℕ) := (ℝ → E d → ℝ) × (ℝ → E d → ℝ)

/-- Weak `L²(0,T;H¹(Ω))` convergence of the first control (the value and its actual spatial
weak derivatives), together with weak-* `L∞(Q)` convergence of both controls. -/
def Model.WeakControlConvergence (P : Model d) (χ : ℕ → ControlProfiles d)
    (χlim : ControlProfiles d) : Prop :=
  let μ := volume.restrict (cylinder P.T P.dom.carrier)
  WeakStarLInfConvergence μ (fun n ↦ Function.uncurry (χ n).1) (Function.uncurry χlim.1) ∧
  WeakStarLInfConvergence μ (fun n ↦ Function.uncurry (χ n).2) (Function.uncurry χlim.2) ∧
  WeakL2Convergence μ (fun n ↦ Function.uncurry (χ n).1) (Function.uncurry χlim.1) ∧
  ∃ (Dχ : ℕ → Fin d → ℝ → E d → ℝ) (Dχlim : Fin d → ℝ → E d → ℝ),
    (∀ n i, P.dom.IsSliceDeriv P.T i (χ n).1 (Dχ n i)) ∧
    (∀ i, P.dom.IsSliceDeriv P.T i χlim.1 (Dχlim i)) ∧
    ∀ i, WeakL2Convergence μ (fun n ↦ Function.uncurry (Dχ n i)) (Function.uncurry (Dχlim i))

/-- Passing the two control-dependent reaction pairings to the limit. The cytotoxic coefficient
is `φ(1 - φ/N)` in `Model.source`; the lactate-source coefficient is `S(φ,z)` in the lactate
equation. Once their products with a test converge in `L¹`, the controls need only converge
weak-*; no pointwise or strong convergence of either control is needed. -/
theorem Model.WeakControlConvergence.reaction_pairings {P : Model d}
    {χs : ℕ → ControlProfiles d} {χ : ControlProfiles d} (hχ : P.WeakControlConvergence χs χ)
    {R : ℝ} (hR : ∀ n, P.ControlBound R (χs n)) (s : ℕ → State d) (slim : State d)
    (v : ℝ × E d → ℝ) :
    let μ := volume.restrict (cylinder P.T P.dom.carrier)
    let c (X : State d) (y : ℝ × E d) := X.φ y.1 y.2 * (1 - X.φ y.1 y.2 / P.N) * v y
    let l (X : State d) (y : ℝ × E d) := P.S (X.φ y.1 y.2) (X.z y.1 y.2) * v y
    MemLp (c slim) 1 μ → MemLp (l slim) 1 μ →
    (∀ n, MemLp (c (s n)) 1 μ) → (∀ n, MemLp (l (s n)) 1 μ) →
    Tendsto (fun n ↦ ∫ y, ‖c (s n) y - c slim y‖ ∂μ) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ y, ‖l (s n) y - l slim y‖ ∂μ) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ y, (χs n).1 y.1 y.2 * c (s n) y ∂μ) atTop
        (𝓝 (∫ y, χ.1 y.1 y.2 * c slim y ∂μ)) ∧
      Tendsto (fun n ↦ ∫ y, (χs n).2 y.1 y.2 * l (s n) y ∂μ) atTop
        (𝓝 (∫ y, χ.2 y.1 y.2 * l slim y ∂μ)) := by
  dsimp only
  intro hc hl hcSeq hlSeq hcLim hlLim
  have h₁ (n : ℕ) := (hR n).2.2.mono (fun _ hy ↦ hy.1)
  have h₂ (n : ℕ) := (hR n).2.2.mono (fun _ hy ↦ hy.2)
  exact ⟨hχ.1.pairing_of_l1Convergence h₁ hcSeq hc hcLim,
    hχ.2.1.pairing_of_l1Convergence h₂ hlSeq hl hlLim⟩

/-- Admissibility with a nonnegative lower threshold gives the physical sign of the
lactate-targeting control in the PDE. -/
theorem AdmissibleData.nonneg_lactateControl {P : Model d} {Ad : AdmissibleData d}
    {χ : ControlProfiles d} (hχ : χ ∈ Ad.admissible P)
    (hlo : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ Ad.lo₂ y.1 y.2) :
    ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2 := by
  have hb := hχ.2.2.2
  filter_upwards [hlo, hb] with y hy hby
  exact hy.trans hby.2.2.1

/-- The unit ball of spatial `H¹(Ω)` with witnesses for each weak derivative, including test
functions that need not vanish at the boundary. The squared norm bounds the function and all
spatial derivatives in `L²(Ω)`. -/
def C2Domain.IsUnitH1Test (D : C2Domain d) (v : E d → ℝ) (Dv : Fin d → E d → ℝ) : Prop :=
  let μ := volume.restrict D.carrier
  MemLp v 2 μ ∧
  (∀ i, MemLp (Dv i) 2 μ ∧ IsWeakPartialDerivOn D.carrier i v (Dv i)) ∧
  eLpNorm v 2 μ ^ 2 + ∑ i, eLpNorm (Dv i) 2 μ ^ 2 ≤ 1

open scoped Classical in
/-- Norm in `(H¹(Ω))'` of the functional represented by an `L²(Ω)` density. Its value outside
`L²(Ω)` is `⊤`, not a finite value from a potentially nonintegrable pairing. -/
noncomputable def C2Domain.lactateDualNorm (D : C2Domain d) (f : E d → ℝ) : ℝ≥0∞ :=
  if MemLp f 2 (volume.restrict D.carrier) then
    ⨆ (v : E d → ℝ) (Dv : Fin d → E d → ℝ) (_ : D.IsUnitH1Test v Dv),
      ENNReal.ofReal |∫ x in D.carrier, f x * v x|
  else ⊤

/-- On `L²` densities, the dual norm bound is exactly a bound on every spatial `H¹` unit test. -/
theorem C2Domain.lactateDualNorm_le_iff (D : C2Domain d) {f : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict D.carrier)) {C : ℝ≥0∞} :
    D.lactateDualNorm f ≤ C ↔
      ∀ v Dv, D.IsUnitH1Test v Dv → ENNReal.ofReal |∫ x in D.carrier, f x * v x| ≤ C := by
  classical
  simp only [C2Domain.lactateDualNorm, ite_eq_left hf, iSup_le_iff]

/-- The zero density represents the zero functional in the spatial `H¹` dual. -/
@[simp] theorem C2Domain.lactateDualNorm_zero (D : C2Domain d) : D.lactateDualNorm 0 = 0 := by
  apply le_antisymm _ bot_le
  exact (D.lactateDualNorm_le_iff (f := 0) (by simp)).mpr (by simp)

/-- An `L²` density defines a bounded functional on spatial `H¹`, with dual norm at most its
`L²` norm. In particular the `⊤` branch is not used for an actual lactate time slice. -/
theorem C2Domain.lactateDualNorm_le_l2 (D : C2Domain d) {f : E d → ℝ}
    (hf : MemLp f 2 (volume.restrict D.carrier)) :
    D.lactateDualNorm f ≤ eLpNorm f 2 (volume.restrict D.carrier) := by
  let μ := volume.restrict D.carrier
  refine (D.lactateDualNorm_le_iff hf).mpr fun v Dv h ↦ ?_
  have hp : eLpNorm v 2 μ ^ 2 ≤ 1 := le_trans le_self_add h.2.2
  have hv : eLpNorm v 2 μ ≤ 1 := by
    by_contra! hlt
    have hsq : eLpNorm v 2 μ ≤ eLpNorm v 2 μ ^ 2 := calc
      _ = eLpNorm v 2 μ * 1 := (mul_one _).symm
      _ ≤ _ := by
        rw [pow_two]
        gcongr
    exact (not_le_of_gt hlt) (hsq.trans hp)
  calc
    _ ≤ eLpNorm (fun x ↦ f x * v x) 1 μ := by
      have hm : AEStronglyMeasurable (fun x ↦ f x * v x) μ :=
        hf.aestronglyMeasurable.mul h.1.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      simpa only [Real.eNorm_eq_ofReal_abs] using
        (eNorm_integral_le_lintegral_eNorm (μ := μ) (fun x ↦ f x * v x))
    _ ≤ eLpNorm f 2 μ * eLpNorm v 2 μ := by
      simpa only [ENNReal.coe_one, one_mul] using
        (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
          (fun a b : ℝ ↦ a * b) 1 (continuous_fst.mul continuous_snd)
          hf.aestronglyMeasurable h.1.aestronglyMeasurable (by simp [norm_mul]))
    _ ≤ eLpNorm f 2 μ * 1 := by gcongr
    _ = _ := mul_one _

/-- Time continuity of an actual state in the four norms used in the compactness argument.
The lactate time slices lie in `L²(Ω)`, but their continuity here is in `(H¹(Ω))'`. -/
structure Model.StateTimeContinuity (P : Model d) (s : State d) : Prop where
  phase : MemCSobolev 0 P.T P.dom.carrier s.φ
  damage : MemCSobolev 0 P.T P.dom.carrier s.z
  lactate_mem : ∀ t ∈ Icc 0 P.T, MemLp (s.σ t) 2 (volume.restrict P.dom.carrier)
  lactate : ∀ t ∈ Icc 0 P.T,
    Tendsto (fun τ ↦ P.dom.lactateDualNorm (s.σ τ - s.σ t)) (𝓝[Icc 0 P.T] t) (𝓝 0)
  displacement : ∀ i : Fin d,
    MemCSobolev 1 P.T P.dom.carrier (fun t x ↦ s.u t x i) ∧
      ∀ t ∈ Icc 0 P.T, MemH10On P.dom.carrier (fun x ↦ s.u t x i)

/-- The state convergence in the first step of the direct-method proof: strong phase and damage
convergence in `C_t L² ∩ L²_t H¹`, strong displacement convergence in `C_t H¹₀`, and strong
lactate convergence in `C_t (H¹)' ∩ L²(Q)`. Its terminal lactate convergence in spatial `L²` is
only weak. The weak convergence of the boundary trace uses the very trace in the Robin term. -/
structure Model.CompactStateConvergence (P : Model d) (s : ℕ → State d) (slim : State d) :
    Prop where
  seq_continuous : ∀ n, P.StateTimeContinuity (s n)
  limit_continuous : P.StateTimeContinuity slim
  phase_uniform : Tendsto (fun n ↦ cSobolevNorm 0 P.T P.dom.carrier ((s n).φ - slim.φ))
    atTop (𝓝 0)
  phase_l2H1 : Tendsto (fun n ↦ P.dom.l2Q P.T ((s n).φ - slim.φ) +
    ∑ i, P.dom.l2Q P.T ((s n).Dφ i - slim.Dφ i)) atTop (𝓝 0)
  damage_uniform : Tendsto (fun n ↦ cSobolevNorm 0 P.T P.dom.carrier ((s n).z - slim.z))
    atTop (𝓝 0)
  damage_l2H1 : Tendsto (fun n ↦ P.dom.l2Q P.T ((s n).z - slim.z) +
    ∑ i, P.dom.l2Q P.T ((s n).Dz i - slim.Dz i)) atTop (𝓝 0)
  lactate_uniform : Tendsto
    (fun n ↦ ⨆ t ∈ Icc 0 P.T, P.dom.lactateDualNorm ((s n).σ t - slim.σ t)) atTop (𝓝 0)
  lactate_l2 : Tendsto (fun n ↦ P.dom.l2Q P.T ((s n).σ - slim.σ)) atTop (𝓝 0)
  lactate_terminal : WeakL2Convergence (volume.restrict P.dom.carrier)
    (fun n ↦ (s n).σ P.T) (slim.σ P.T)
  lactate_trace : WeakL2Convergence ((volume.restrict (Ioo 0 P.T)).prod P.dom.surface)
    (fun n ↦ Function.uncurry (s n).σb) (Function.uncurry slim.σb)
  displacement_uniform : ∀ i : Fin d, Tendsto (fun n ↦ cSobolevNorm 1 P.T P.dom.carrier
    (fun t x ↦ (s n).u t x i - slim.u t x i)) atTop (𝓝 0)
  phase_timeDeriv : WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry (s n).φt) (Function.uncurry slim.φt)
  phase_hess : ∀ i j, WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry ((s n).D2φ i j)) (Function.uncurry (slim.D2φ i j))
  lactate_grad : ∀ i, WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry ((s n).Dσ i)) (Function.uncurry (slim.Dσ i))
  velocity : ∀ i, WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n y ↦ (s n).w y.1 y.2 i) (fun y ↦ slim.w y.1 y.2 i)
  velocity_grad : ∀ i j, WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry ((s n).Dw i j)) (Function.uncurry (slim.Dw i j))
  damage_timeDeriv : WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry (s n).zt) (Function.uncurry slim.zt)
  damage_hess : ∀ i j, WeakL2Convergence (volume.restrict (cylinder P.T P.dom.carrier))
    (fun n ↦ Function.uncurry ((s n).D2z i j)) (Function.uncurry (slim.D2z i j))
  pointwise : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
    Tendsto (fun n ↦ (s n).φ y.1 y.2) atTop (𝓝 (slim.φ y.1 y.2)) ∧
    Tendsto (fun n ↦ (s n).σ y.1 y.2) atTop (𝓝 (slim.σ y.1 y.2)) ∧
    Tendsto (fun n ↦ (s n).z y.1 y.2) atTop (𝓝 (slim.z y.1 y.2))

/-- A closed interval bounding all approximating damage profiles still bounds the limit damage;
when the interval is strictly inside `(0,1)`, this preserves separation of the potential. -/
theorem Model.CompactStateConvergence.damage_separation {P : Model d}
    {s : ℕ → State d} {slim : State d} (h : P.CompactStateConvergence s slim) {a b : ℝ}
    (hab : ∀ n, ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
      a ≤ (s n).z y.1 y.2 ∧ (s n).z y.1 y.2 ≤ b) :
    ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier),
      a ≤ slim.z y.1 y.2 ∧ slim.z y.1 y.2 ≤ b := by
  filter_upwards [ae_all_iff.mpr hab, h.pointwise] with y hy ht
  exact isClosed_Icc.mem_of_tendsto ht.2.2 (Eventually.of_forall hy)

end Domains.Biology.CancerGenomics.LactateDamageControl
