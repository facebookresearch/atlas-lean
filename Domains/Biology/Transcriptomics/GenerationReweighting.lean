/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.BranchingSDE.Events
public import Domains.Biology.Transcriptomics.BranchingSDE.Empirical
public import MathlibExt.Probability.SDE.KilledDynkin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Removing proliferation by generation reweighting

Each individual address of depth `m` contributes the same expectation: along one
underlying diffusion the survival factor is multiplied by the `m`-th power of the
accumulated birth rate divided by `m!`. Conditioning first on a division age lets us
use deterministic-time Brownian increments. Binary multiplicities cancel the
weights `2⁻ᵐ`, and the exponential series leaves only the accumulated death rate.

## References

- [E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation via
  lineage tracing* (§3.2, Corollary 6 and its proof)][ventre2026trajectory].
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open MetaMathlibExt.Probability.SDE
open WantedExt.Biology.GenerationStructuredBranchingSDEWanted
open scoped NNReal ENNReal Topology

namespace WantedExt.Biology.GenerationReweightingWanted

/-- Pathwise reweighted empirical measure at time `t`: each living cell `a` contributes its current
position with weight `2 ^ (-a.length)`, i.e. each observed cell is weighted by `2 ^ (-m)` for its
number `m` of recorded divisions. -/
@[expose] noncomputable def reweightedEmpirical {g : ℕ} {Ω : Type*} (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) : Measure (State g) := by
  classical
  exact Measure.sum (fun a : Cell =>
    if Alive G t ω a then ((2 : ℝ≥0∞)⁻¹ ^ a.length) • Measure.dirac (position G t ω a)
    else 0)

/-- Reweighted distribution `ρ̄ t = ∑ m ≥ 0, 2 ^ (-m) • ρ t m`, where `ρ = intensity P G t`. -/
@[expose] noncomputable def reweightedIntensity {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) : Measure (State g) :=
  Measure.sum (fun m : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ m) • intensity P G t (m : ℤ))

/-- Weak right-hand side of the reweighted equation at time `t` for a test `θ`:
`∫ (L θ - (d t) θ) dρ̄`, where `L = diffusionOperator Ψ τ t` and `ρ̄ = reweightedIntensity P G t`.
The division rate `b` is absent: proliferation has been reweighted away. -/
@[expose] noncomputable def reweightedRHS {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (Ψ d : ℝ≥0 → State g → ℝ) (τ : ℝ)
    (θ : State g → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ x, diffusionOperator Ψ τ t θ x - d t x * θ x ∂reweightedIntensity P G t

/-- Law `p t` of the underlying non-branching SDE `dX = -∇Ψ dt + √τ dB`, realized by the founder
cell's diffusion path, which solves the gradient SDE for all times under `IsBranchingSDE`. -/
@[expose] noncomputable def founderDiffusionLaw {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) : Measure (State g) :=
  P.map (fun ω => G.path [] ω t)

section ScalarDriverLaws

private abbrev ScalarPath := C(ℝ≥0, ℝ)

private lemma aemeasurable_lift_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, AEMeasurable (B t) P) :
    AEMeasurable (fun ω => liftPath (B · ω)) P := aemeasurable_liftPath hB

private lemma map_map_ae {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {P : Measure X} {f : X → Y} {g : Y → Z}
    (hf : AEMeasurable f P) (hg : Measurable g) : (P.map f).map g = P.map (g ∘ f) :=
  AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf

private lemma brownian_path_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : Measure Ω₁} {Q : Measure Ω₂} {B : ℝ≥0 → Ω₁ → ℝ} {W : ℝ≥0 → Ω₂ → ℝ}
    (hB : IsBrownianReal B P) (hW : IsBrownianReal W Q) :
    P.map (fun ω => liftPath (B · ω)) = Q.map (fun ω => liftPath (W · ω)) := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  let _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  let U := fun ω => liftPath (B · ω)
  let V := fun ω => liftPath (W · ω)
  have hU : AEMeasurable U P := aemeasurable_lift_real hB.aemeasurable
  have hV : AEMeasurable V Q := aemeasurable_lift_real hW.aemeasurable
  let f : ScalarPath → (ℝ≥0 → ℝ) := fun p t => p t
  have hf : Measurable f := measurable_pi_iff.2 ContinuousMap.measurable_eval
  have hm : (P.map U).map f = (Q.map V).map f := by
    apply IsProjectiveLimit.unique (P := BrownianReal.projectiveFamily)
    · intro I
      have h1 : Measurable (I.restrict ∘ f) := I.measurable_restrict.comp hf
      rw [Measure.map_map I.measurable_restrict hf]
      rw [map_map_ae hU h1]
      refine (Measure.map_congr ?_).trans (hB.hasLaw I).map_eq
      filter_upwards [hB.cont] with ω hω
      change I.restrict (f (liftPath (B · ω))) = _
      rw [liftPath_of_continuous (B · ω) hω]
      rfl
    · intro I
      have h1 : Measurable (I.restrict ∘ f) := I.measurable_restrict.comp hf
      rw [Measure.map_map I.measurable_restrict hf]
      rw [map_map_ae hV h1]
      refine (Measure.map_congr ?_).trans (hW.hasLaw I).map_eq
      filter_upwards [hW.cont] with ω hω
      change I.restrict (f (liftPath (W · ω))) = _
      rw [liftPath_of_continuous (W · ω) hω]
      rfl
  have he : liftPath ∘ f = id := by
    funext p
    exact liftPath_of_continuous (fun t => p t) p.continuous
  have heq := congrArg (Measure.map (liftPath (E := ℝ))) hm
  rw [Measure.map_map measurable_liftPath hf, Measure.map_map measurable_liftPath hf,
    he, Measure.map_id, Measure.map_id] at heq
  exact heq


private noncomputable def packDriver {g : ℕ} {Ω : Type*} (D : Drivers g Ω)
    (i : DriverIndex g) (ω : Ω) : DriverValue g := packDrivers D ω i

private lemma iIndepFun_packDriver_family {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Drivers g Ω} (h : iIndepFun (driverFamily D) P) :
    iIndepFun (packDriver D) P :=
  h.comp (fun _ => Sum.map liftPath id) (fun _ => measurable_liftPath.sumMap measurable_id)

private lemma aemeasurable_packDriver {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (h₀ : HasLaw D.initial μ₀ P) (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P) :
    ∀ i, AEMeasurable (packDriver D i) P := by
  rintro (_ | ⟨a, k | c⟩)
  · exact measurable_inr.comp_aemeasurable (measurable_inr.comp_aemeasurable h₀.aemeasurable)
  · exact measurable_inl.comp_aemeasurable (aemeasurable_lift_real (hB a k).aemeasurable)
  · cases c
    · exact measurable_inr.comp_aemeasurable
        (measurable_inl.comp_aemeasurable (hE a).aemeasurable)
    · exact measurable_inr.comp_aemeasurable
        (measurable_inl.comp_aemeasurable (hM a).aemeasurable)

private lemma indepFun_pi_of_indepFun_pairs {ι X Y Ω : Type*} [Finite ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ι → Ω → X} {G : ι → Ω → Y}
    (hpair : iIndepFun (fun i ω => (F i ω, G i ω)) P)
    (hf : ∀ i, AEMeasurable (F i) P) (hg : ∀ i, AEMeasurable (G i) P)
    (hi : ∀ i, IndepFun (F i) (G i) P) :
    IndepFun (fun ω i => F i ω) (fun ω i => G i ω) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A := fun i => P.map (F i)
  let B := fun i => P.map (G i)
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y ι
  have ha (i : ι) : IsProbabilityMeasure (A i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i)).mpr inferInstance
  have hb (i : ι) : IsProbabilityMeasure (B i) :=
    (Measure.isProbabilityMeasure_map_iff (hg i)).mpr inferInstance
  have hfpi := (hpair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)).map_fun_eq_pi_map hf
  have hgpi := (hpair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)).map_fun_eq_pi_map hg
  have hpp : P.map (fun ω i => (F i ω, G i ω)) = Measure.pi (fun i => (A i).prod (B i)) := by
    rw [hpair.map_fun_eq_pi_map (fun i => (hf i).prodMk (hg i))]
    congr 1
    funext i
    exact (hi i).map_prod_eq_prod_map_map (hf i) (hg i)
  have hF : AEMeasurable (fun ω i => F i ω) P := aemeasurable_pi_iff.2 hf
  have hG : AEMeasurable (fun ω i => G i ω) P := aemeasurable_pi_iff.2 hg
  refine (indepFun_iff_map_prod_eq_prod_map_map hF hG).2 ?_
  change P.map (e ∘ fun ω i => (F i ω, G i ω)) = _
  rw [← map_map_ae (aemeasurable_pi_iff.2 fun i => (hf i).prodMk (hg i)) e.measurable, hpp]
  exact (measurePreserving_arrowProdEquivProdArrow X Y ι A B).map_eq.trans
    (congrArg₂ Measure.prod hfpi.symm hgpi.symm)

private def futurePath (u : ℝ≥0) (w : ScalarPath) : ScalarPath :=
  ⟨fun t => w (u + t) - w u,
    (w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

private lemma measurable_futurePath (u : ℝ≥0) : Measurable (futurePath u) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval (u + t)).sub (ContinuousMap.measurable_eval u)

private lemma measurable_pastPath (u : ℝ≥0) : Measurable (truncatePath (E := ℝ) u) :=
  measurable_truncatePath.comp (measurable_const.prodMk measurable_id)

private lemma brownian_continuousPath_future_indep_past {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (u : ℝ≥0) :
    IndepFun (fun ω => futurePath u (liftPath (B · ω)))
      (fun ω => truncatePath u (liftPath (B · ω))) P := by
  have hcomp : Measurable (fun w : (Set.Iic u → ℝ) => liftPath
      (fun t => w ⟨min t u, min_le_right _ _⟩)) :=
    measurable_liftPath.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  have hi := (h.toIsPreBrownianReal.indepFun_shift u).comp measurable_liftPath hcomp
  refine hi.congr ?_ ?_
  · filter_upwards [h.cont] with ω hω
    have hc : Continuous (fun t => B (u + t) ω - B u ω) :=
      (hω.comp (continuous_const.add continuous_id)).sub continuous_const
    simp only [Function.comp_apply]
    rw [liftPath_of_continuous _ hω, liftPath_of_continuous _ hc]
    rfl
  · filter_upwards [h.cont] with ω hω
    have hc : Continuous (fun t => B (min t u) ω) :=
      hω.comp (continuous_id.min continuous_const)
    simp only [Function.comp_apply]
    rw [liftPath_of_continuous _ hω, liftPath_of_continuous _ hc]
    ext t
    rw [truncatePath_apply]
    rfl

private noncomputable def scalarDriver {g : ℕ} {Ω : Type*} (D : Drivers g Ω)
    (a : Cell) (k : Fin g) (ω : Ω) : ScalarPath :=
  liftPath (fun t => D.brownian a t ω k)

private lemma iIndepFun_scalarDriver {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Drivers g Ω} (hind : iIndepFun (driverFamily D) P) (a : Cell) :
    iIndepFun (scalarDriver D a) P := by
  let j : Fin g → DriverIndex g := fun k => .inr (a, .inl k)
  have hj : Injective j := by
    intro x y h
    simpa only [j, Sum.inr.injEq, Prod.mk.injEq, true_and, Sum.inl.injEq] using h
  let pr : DriverValue g → ScalarPath := Sum.elim id (fun _ => 0)
  exact ((iIndepFun_packDriver_family hind).precomp hj).comp (fun _ => pr)
    (fun _ => measurable_id.sumElim measurable_const)

private lemma futurePath_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (u : ℝ≥0) :
    (fun ω => futurePath u (liftPath (B · ω))) =ᵐ[P]
      (fun ω => liftPath (fun s => B (u+s) ω - B u ω)) := by
  filter_upwards [h.cont] with ω hω
  have hc : Continuous (fun s => B (u+s) ω - B u ω) :=
    (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [liftPath_of_continuous _ hω, liftPath_of_continuous _ hc]
  rfl

private lemma vectorBrownian_markov {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Drivers g Ω}
    (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (a b : Cell) (u : ℝ≥0) :
    IndepFun (fun ω k => futurePath u (scalarDriver D a k ω))
      (fun ω k => truncatePath u (scalarDriver D a k ω)) P ∧
    P.map (fun ω k => futurePath u (scalarDriver D a k ω)) =
      P.map (fun ω k => scalarDriver D b k ω) := by
  have hA (k : Fin g) : AEMeasurable (scalarDriver D a k) P :=
    aemeasurable_lift_real (hB a k).aemeasurable
  have hF (k : Fin g) : AEMeasurable (fun ω => futurePath u (scalarDriver D a k ω)) P :=
    (measurable_futurePath u).comp_aemeasurable (hA k)
  have hG (k : Fin g) : AEMeasurable (fun ω => truncatePath u (scalarDriver D a k ω)) P :=
    (measurable_pastPath u).comp_aemeasurable (hA k)
  have hP := (iIndepFun_scalarDriver hind a).comp
    (fun _ x => (futurePath u x, truncatePath u x))
      (fun _ => (measurable_futurePath u).prodMk (measurable_pastPath u))
  constructor
  · exact indepFun_pi_of_indepFun_pairs hP hF hG
      (fun k => brownian_continuousPath_future_indep_past (hB a k) u)
  · have hFi := (iIndepFun_scalarDriver hind a).comp (fun _ => futurePath u)
      (fun _ => measurable_futurePath u)
    have hBi := iIndepFun_scalarDriver hind b
    have hBV (k : Fin g) : AEMeasurable (scalarDriver D b k) P :=
      aemeasurable_lift_real (hB b k).aemeasurable
    rw [hFi.map_fun_eq_pi_map hF, hBi.map_fun_eq_pi_map hBV]
    congr 1
    funext k
    exact (Measure.map_congr (futurePath_ae_eq (hB a k) u)).trans
      (brownian_path_map_eq ((hB a k).shift u) (hB b k))

private lemma indepFun_prod_assoc {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) (hz : AEMeasurable z P)
    (hxyz : IndepFun x (fun ω => (y ω, z ω)) P) (hyz : IndepFun y z P) :
    IndepFun (fun ω => (x ω, y ω)) z P := by
  let A := P.map x
  let B := P.map y
  let C := P.map z
  have hB : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  have hC : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  let e : (X × Y) × Z ≃ᵐ X × Y × Z := MeasurableEquiv.prodAssoc
  have hall : P.map (fun ω => (x ω, y ω, z ω)) = A.prod (B.prod C) := by
    rw [hxyz.map_prod_eq_prod_map_map hx (hy.prodMk hz), hyz.map_prod_eq_prod_map_map hy hz]
  have hmy : P.map (fun ω => (x ω, y ω)) = A.prod B := by
    have hxy := hxyz.comp measurable_id (measurable_fst : Measurable (Prod.fst : Y × Z → Y))
    exact hxy.map_prod_eq_prod_map_map hx hy
  refine (indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy) hz).2 ?_
  rw [hmy, ← (measurePreserving_prodAssoc A B C).symm.map_eq, ← hall]
  exact (map_map_ae (hx.prodMk (hy.prodMk hz)) e.symm.measurable).symm

private lemma initial_indep_scalarDriver {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Drivers g Ω} (hind : iIndepFun (driverFamily D) P)
    (hm : ∀ i, AEMeasurable (packDriver D i) P) (a : Cell) :
    IndepFun D.initial (fun ω k => scalarDriver D a k ω) P := by
  classical
  let si : DriverIndex g := .inl ()
  let j : Fin g → DriverIndex g := fun k => .inr (a, .inl k)
  let S : Finset (DriverIndex g) := {si}
  let T : Finset (DriverIndex g) := Finset.univ.image j
  have hST : Disjoint S T := by simp [S, T, si, j]
  have hi := (iIndepFun_packDriver_family hind).indepFun_finset₀ S T hST hm
  let p₀ : DriverValue g → State g := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id)
  let pB : DriverValue g → ScalarPath := Sum.elim id (fun _ => 0)
  have hp₀ : Measurable p₀ := measurable_const.sumElim (measurable_const.sumElim measurable_id)
  have hpB : Measurable pB := measurable_id.sumElim measurable_const
  have hSm : si ∈ S := Finset.mem_singleton_self _
  have hTm (k : Fin g) : j k ∈ T := Finset.mem_image_of_mem j (Finset.mem_univ k)
  have h1 : Measurable (fun f : S → DriverValue g => p₀ (f ⟨si, hSm⟩)) :=
    hp₀.comp (measurable_pi_apply _)
  have h2 : Measurable (fun f : T → DriverValue g => fun k : Fin g => pB (f ⟨j k, hTm k⟩)) :=
    measurable_pi_iff.2 fun k => hpB.comp (measurable_pi_apply (⟨j k, hTm k⟩ : ↥T))
  exact hi.comp h1 h2

end ScalarDriverLaws

section TimeShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma toNNReal_add_coe {r : ℝ} (hr : 0 ≤ r) (u : ℝ≥0) :
    ((u : ℝ) + r).toNNReal = u + r.toNNReal := by
  apply NNReal.eq
  calc
    _ = (u : ℝ) + r := Real.coe_toNNReal _ (add_nonneg u.2 hr)
    _ = _ := by rw [NNReal.coe_add, Real.coe_toNNReal _ hr]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma shiftedIntegral (F : ℝ≥0 → E → E) (a u v : ℝ≥0) (x : C(ℝ≥0, E)) :
    (∫ r in (u : ℝ)..((u + v : ℝ≥0) : ℝ), F (a + r.toNNReal) (x r.toNNReal)) =
      ∫ r in (0 : ℝ)..(v : ℝ), F (a + u + r.toNNReal) (x (u + r.toNNReal)) := by
  let f : ℝ → E := fun r => F (a + r.toNNReal) (x r.toNNReal)
  calc
    _ = ∫ r in (0 : ℝ)..(v : ℝ), f ((u : ℝ) + r) := by
      simpa only [zero_add, add_zero, NNReal.coe_add, add_comm (u : ℝ) (v : ℝ), f] using
        (intervalIntegral.integral_comp_add_left (f := f) (a := 0) (b := (v : ℝ)) (u : ℝ)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_Ioo_of_le v.2
      intro r hr
      simp only [f, toNNReal_add_coe hr.1.le u, add_assoc]

private lemma solution_shift {F : ℝ≥0 → E → E} (hF : Measurable (Function.uncurry F))
    (K : ℝ≥0) (hK : ∀ s, LipschitzWith K (F s))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (a T u v : ℝ≥0) (x w : C(ℝ≥0, E)) (huv : u + v ≤ T)
    (hx : ∀ s ≤ T, x s = w s + ∫ r in (0 : ℝ)..(s : ℝ), F (a + r.toNNReal) (x r.toNNReal)) :
    x (u + v) = x u + (w (u + v) - w u) +
      ∫ r in (0 : ℝ)..(v : ℝ), F (a + u + r.toNNReal) (x (u + r.toNNReal)) := by
  have hu : u ≤ T := (le_add_right le_rfl).trans huv
  have hi := shifted_drift_intervalIntegrable hF K hK h0 a x
  rw [← shiftedIntegral F a u v x, hx (u + v) huv, hx u hu,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u (u + v : ℝ≥0))]
  abel

end TimeShift

section StagePaths

variable {g : ℕ}

private abbrev Noise (g : ℕ) := Fin g → C(ℝ≥0, ℝ)

private def vectorize (w : Noise g) : C(ℝ≥0, State g) :=
  ⟨fun t => WithLp.toLp 2 (fun k => w k t),
    (PiLp.continuous_toLp 2 (fun _ : Fin g => ℝ)).comp (continuous_pi fun k => (w k).continuous)⟩

private lemma measurable_vectorize : Measurable (vectorize (g := g)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin g => ℝ)).measurable.comp
    (measurable_pi_iff.2 fun k => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply k))

private noncomputable def forcedPath (τ : ℝ) (x : State g) (w : Noise g) : C(ℝ≥0, State g) :=
  ⟨fun t => x + Real.sqrt τ • (vectorize w t - vectorize w 0), by fun_prop⟩

private lemma measurable_forcedPath (τ : ℝ) :
    Measurable (fun p : State g × Noise g => forcedPath τ p.1 p.2) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h (s : ℝ≥0) : Measurable (fun p : State g × Noise g => vectorize p.2 s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_vectorize.comp measurable_snd)
  have x : Measurable (fun p : State g × Noise g =>
      Real.sqrt τ • (vectorize p.2 t - vectorize p.2 0)) :=
    ((h t).sub (h 0)).const_smul (Real.sqrt τ)
  exact measurable_fst.add x

section Path

variable {F : ℝ≥0 → State g → State g}
  (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
  (hK : ∀ s, LipschitzWith K (F s))
  (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)

private noncomputable def stagePath (τ : ℝ) (a T : ℝ≥0) (z : State g × Noise g) : C(ℝ≥0, State g) :=
  solutionThrough hF K hK h0 a T (forcedPath τ z.1 z.2)

private lemma measurable_stagePath (τ : ℝ) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × State g × Noise g => stagePath hF K hK h0 τ p.1 p.2.1 p.2.2) :=
  (measurable_solutionThrough hF K hK h0).comp (measurable_fst.prodMk
    (measurable_snd.fst.prodMk ((measurable_forcedPath τ).comp measurable_snd.snd)))

private lemma stagePath_eq (τ : ℝ) (a T : ℝ≥0) (z : State g × Noise g) :
    ∀ u ≤ T, stagePath hF K hK h0 τ a T z u = forcedPath τ z.1 z.2 u +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (stagePath hF K hK h0 τ a T z r.toNNReal) :=
  solutionThrough_eq hF K hK h0 a T (forcedPath τ z.1 z.2)

private lemma stagePath_eqOn (τ : ℝ) (a T : ℝ≥0) (z : State g × Noise g)
    (x : C(ℝ≥0, State g))
    (hx : ∀ u ≤ T, x u = forcedPath τ z.1 z.2 u +
      ∫ r in (0 : ℝ)..(u : ℝ), F (a + r.toNNReal) (x r.toNNReal)) :
    stagePath hF K hK h0 τ a T z = truncatePath T x :=
  solutionThrough_eq_truncate_of_solution hF K hK h0 hx

end Path

private abbrev Rate (g : ℕ) := ℝ≥0 → State g → ℝ

private def rateAlong (b : Rate g) (a : ℝ≥0) (x : C(ℝ≥0, State g)) (r : ℝ) : ℝ :=
  b (a + r.toNNReal) (x r.toNNReal)

private lemma measurable_rateAlong {b : Rate g} (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : (ℝ≥0 × C(ℝ≥0, State g)) × ℝ => rateAlong b p.1.1 p.1.2 p.2) := by
  have hev : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun f => f.continuous) ContinuousMap.measurable_eval
  exact hb.comp ((measurable_fst.fst.add (measurable_real_toNNReal.comp measurable_snd)).prodMk
    (hev.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst.snd)))

private lemma integratedIntensity_eq_of_prefix (r : Rate g) (s H : ℝ≥0)
    {x y : C(ℝ≥0, State g)} (h : ∀ u ≤ H, x u = y u) (u : ℝ≥0) (hu : u ≤ H) :
    integratedIntensity (rateAlong r s x) u = integratedIntensity (rateAlong r s y) u := by
  apply intervalIntegral.integral_congr_Ioo_of_le u.2
  intro v hv
  have hV : v.toNNReal ≤ H := by
    have hle : (v.toNNReal : ℝ) ≤ (H : ℝ) :=
      (Real.coe_toNNReal _ hv.1.le).trans_le (hv.2.le.trans hu)
    exact_mod_cast hle
  change r (s + v.toNNReal) (x v.toNNReal) = r (s + v.toNNReal) (y v.toNNReal)
  rw [h v.toNNReal hV]

end StagePaths

section DeterministicRenewal

private lemma absContinuous_pow {f : ℝ → ℝ} {a t : ℝ}
    (h : AbsolutelyContinuousOnInterval f a t) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun u => f u ^ n) a t := by
  induction n with
  | zero =>
    have hconst : LipschitzWith 0 (fun _ : ℝ => (1 : ℝ)) := .of_dist_le_mul fun _ _ => by simp
    simpa only [pow_zero] using
      hconst.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := t)
  | succ n ih =>
    have he : (fun u => f u ^ (n + 1)) = (fun u => f u ^ n) * f := by
      funext u
      exact pow_succ (f u) n
    rw [he]
    exact ih.mul h

private lemma integral_remaining_pow {f : ℝ → ℝ} {a t : ℝ} (h : IntervalIntegrable f volume a t)
    (n : ℕ) :
    (∫ u in a..t, f u * (∫ r in u..t, f r) ^ n) =
      (∫ r in a..t, f r) ^ (n + 1) / ((n : ℝ) + 1) := by
  let A : ℝ → ℝ := fun u => ∫ r in u..t, f r
  have As : A = fun u => -∫ r in t..u, f r :=
    funext fun u => intervalIntegral.integral_symm (f := f) (μ := volume) t u
  have hA : AbsolutelyContinuousOnInterval A a t := by
    rw [As]
    exact (h.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc).neg
  have hc := (absContinuous_pow hA (n + 1)).integral_deriv_eq_sub
  have hda : (∫ u in a..t, deriv (fun s => A s ^ (n + 1)) u) =
      ∫ u in a..t, -((n : ℝ) + 1) * (f u * A u ^ n) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h.ae_hasDerivAt_integral] with u hu hu'
    have hd : HasDerivAt A (-f u) u := by
      rw [As]
      exact (hu (uIoc_subset_uIcc hu') t right_mem_uIcc).neg
    rw [(hd.fun_pow (n + 1)).deriv, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [hda, intervalIntegral.integral_const_mul] at hc
  have ht : A t = 0 := intervalIntegral.integral_same
  rw [ht, zero_pow (Nat.succ_ne_zero n), zero_sub] at hc
  change (∫ u in a..t, f u * A u ^ n) = _
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mpr
  change (∫ u in a..t, f u * A u ^ n) * ((n : ℝ) + 1) = A a ^ (n + 1)
  linarith only [hc]

private lemma sum_generation_weights {B D : ℝ} (hB : 0 ≤ B) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(B + D)) * (B ^ n / (n.factorial : ℝ)))) =
      ENNReal.ofReal (Real.exp (-D)) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(B + D)) * (B ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial B).mul_left _
  have hpow : (∑' n : ℕ, B ^ n / (n.factorial : ℝ)) = Real.exp B := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp B).tsum_eq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left, hpow,
    ← Real.exp_add]
  rw [show -(B + D) + B = -D by ring]

private lemma renewal_generation_step {b d : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hb : IntervalIntegrable b volume 0 t) (hd : IntervalIntegrable d volume 0 t) (n : ℕ) :
    (∫ u in (0 : ℝ)..t, Real.exp (-(∫ r in (0 : ℝ)..u, b r + d r)) * b u *
        (Real.exp (-(∫ r in u..t, b r + d r)) *
          ((∫ r in u..t, b r) ^ n / (n.factorial : ℝ)))) =
      Real.exp (-(∫ r in (0 : ℝ)..t, b r + d r)) *
        ((∫ r in (0 : ℝ)..t, b r) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  let A := Real.exp (-(∫ r in (0 : ℝ)..t, b r + d r))
  have hi : IntervalIntegrable (fun r => b r + d r) volume 0 t := hb.add hd
  have he : (∫ u in (0 : ℝ)..t, Real.exp (-(∫ r in (0 : ℝ)..u, b r + d r)) * b u *
      (Real.exp (-(∫ r in u..t, b r + d r)) *
        ((∫ r in u..t, b r) ^ n / (n.factorial : ℝ)))) =
      ∫ u in (0 : ℝ)..t, A / (n.factorial : ℝ) * (b u * (∫ r in u..t, b r) ^ n) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro u hu
    have hu0 : IntervalIntegrable (fun r => b r + d r) volume 0 u :=
      hi.mono_set (by
        rw [uIcc_of_le ht]
        exact uIcc_subset_Icc ⟨le_rfl, ht⟩ ⟨hu.1.le, hu.2.le⟩)
    have hut : IntervalIntegrable (fun r => b r + d r) volume u t :=
      hi.mono_set (by
        rw [uIcc_of_le ht]
        exact uIcc_subset_Icc ⟨hu.1.le, hu.2.le⟩ ⟨ht, le_rfl⟩)
    have hprod : Real.exp (-(∫ r in (0 : ℝ)..u, b r + d r)) *
        Real.exp (-(∫ r in u..t, b r + d r)) = A := by
      rw [← Real.exp_add, ← neg_add, intervalIntegral.integral_add_adjacent_intervals hu0 hut]
    calc
      _ = (Real.exp (-(∫ r in (0 : ℝ)..u, b r + d r)) *
            Real.exp (-(∫ r in u..t, b r + d r))) / (n.factorial : ℝ) *
            (b u * (∫ r in u..t, b r) ^ n) := by ring
      _ = _ := by rw [hprod]
  rw [he, intervalIntegral.integral_const_mul, integral_remaining_pow hb,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  change A / (n.factorial : ℝ) * ((∫ r in (0 : ℝ)..t, b r) ^ (n + 1) / ((n : ℝ) + 1)) = _
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [A]
  field_simp

private lemma lintegral_renewal_generation {b d : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hb : Measurable b) (hd : Measurable d)
    (hb0 : ∀ u, 0 ≤ b u) (hd0 : ∀ u, 0 ≤ d u) (hC : ∀ u, b u + d u ≤ C) (n : ℕ) :
    (∫⁻ u in Ioc (0 : ℝ) t,
      ENNReal.ofReal (b u * Real.exp (-(∫ r in (0 : ℝ)..u, b r + d r))) *
      ENNReal.ofReal (Real.exp (-(∫ r in u..t, b r + d r)) *
        ((∫ r in u..t, b r) ^ n / (n.factorial : ℝ)))) =
      ENNReal.ofReal (Real.exp (-(∫ r in (0 : ℝ)..t, b r + d r)) *
        ((∫ r in (0 : ℝ)..t, b r) ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
  let R := fun u => b u + d u
  have hRn (u : ℝ) : 0 ≤ R u := add_nonneg (hb0 u) (hd0 u)
  have hBC (u : ℝ) : b u ≤ C := (le_add_of_nonneg_right (hd0 u)).trans (hC u)
  have hC0 : 0 ≤ C := (hb0 0).trans (hBC 0)
  have hRI := intervalIntegrable_of_measurable_bounded_nonneg (hb.add hd) hRn hC
  have hBI := intervalIntegrable_of_measurable_bounded_nonneg hb hb0 hBC
  let A (u : ℝ) := Real.exp (-(∫ r in (0 : ℝ)..u, R r))
  let H (u : ℝ) := Real.exp (-(∫ r in u..t, R r))
  let B (u : ℝ) := ∫ r in u..t, b r
  let f (u : ℝ) := A u * b u * (H u * (B u ^ n / (n.factorial : ℝ)))
  have hA : Continuous A :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive hRI 0).neg
  have hH : Continuous H := by
    have he : H = fun u => Real.exp (∫ r in t..u, R r) := by
      funext u
      dsimp only [H]
      rw [intervalIntegral.integral_symm t u, neg_neg]
    rw [he]
    exact Real.continuous_exp.comp (intervalIntegral.continuous_primitive hRI t)
  have hB : Continuous B := by
    have he : B = fun u => -∫ r in t..u, b r :=
      funext fun u => intervalIntegral.integral_symm t u
    rw [he]
    exact (intervalIntegral.continuous_primitive hBI t).neg
  have hfm : Measurable f :=
    (hA.measurable.mul hb).mul (hH.measurable.mul ((hB.measurable.pow_const n).div_const _))
  have nonnegB {u : ℝ} (hu : u ≤ t) : 0 ≤ B u :=
    intervalIntegral.integral_nonneg hu fun r _ => hb0 r
  have hf0 (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : 0 ≤ f u := by
    dsimp only [f]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hb0 u))
      (mul_nonneg (Real.exp_pos _).le (by positivity [nonnegB hu.2]))
  have hfi : IntegrableOn f (Ioc (0 : ℝ) t) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hfm.aestronglyMeasurable
      (C * ((C * t) ^ n / (n.factorial : ℝ))) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 t))]
      with u hu
    have hA1 : A u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hu.1.le fun r _ => hRn r))
    have hH1 : H u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hu.2 fun r _ => hRn r))
    have hBu : B u ≤ C * t := by
      calc
        _ ≤ ∫ _ in u..t, C := intervalIntegral.integral_mono_on hu.2 (hBI u t)
          intervalIntegrable_const (fun r _ => hBC r)
        _ = (t - u) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ _ := by rw [mul_comm C t]; gcongr; linarith [hu.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 u hu)]
    dsimp only [f]
    calc
      _ ≤ 1 * C * (1 * ((C * t) ^ n / (n.factorial : ℝ))) := by
        have hB0 := nonnegB hu.2
        have hbu0 := hb0 u
        have hbu1 := hBC u
        gcongr
      _ = _ := by simp
  calc
    _ = ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (f u) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro u _
      change ENNReal.ofReal (b u * A u) * ENNReal.ofReal (H u * (B u ^ n / (n.factorial : ℝ))) =
        ENNReal.ofReal (f u)
      rw [← ENNReal.ofReal_mul (mul_nonneg (hb0 u) (Real.exp_pos _).le)]
      congr 1
      dsimp only [f]
      ring
    _ = ENNReal.ofReal (∫ u in Ioc (0 : ℝ) t, f u) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hfi
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 t))]
        with u hu using hf0 u hu
    _ = _ := by
      congr 1
      rw [← intervalIntegral.integral_of_le ht]
      exact renewal_generation_step ht (hBI 0 t)
        (intervalIntegrable_of_measurable_bounded_nonneg hd hd0
        (fun u => (le_add_of_nonneg_left (hb0 u)).trans (hC u)) 0 t) n

end DeterministicRenewal

section RenewalKernel

variable {g : ℕ}

private lemma lintegral_replace_independent {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    {x : Ω → X} {y z : Ω → Y} (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hz : AEMeasurable z P) (hind : IndepFun x y P) (hmap : P.map y = P.map z)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (x ω, y ω) ∂P) = ∫⁻ ω, ∫⁻ ξ, f (x ω, z ξ) ∂P ∂P := by
  have hm : IsProbabilityMeasure (P.map z) :=
    (Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance
  rw [← lintegral_map' hf.aemeasurable (hx.prodMk hy), hind.map_prod_eq_prod_map_map hx hy,
    hmap, lintegral_prod _ hf.aemeasurable]
  have hfx : Measurable (fun v : X => ∫⁻ p, f (v, p) ∂P.map z) := hf.lintegral_prod_right'
  calc
    _ = ∫⁻ ω, ∫⁻ p, f (x ω, p) ∂P.map z ∂P :=
      lintegral_map' (g := x) hfx.aemeasurable hx
    _ = _ := by
      apply lintegral_congr
      intro ω
      exact lintegral_map' (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable hz

private lemma scalarArray_AEMeasurable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Drivers g Ω} {a : Cell} (hB : ∀ k, IsBrownianReal (fun t ω => D.brownian a t ω k) P) :
    AEMeasurable (fun ω k => scalarDriver D a k ω) P :=
  aemeasurable_pi_iff.2 (fun k => aemeasurable_lift_real (hB k).aemeasurable)

private lemma driver_future_average {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (a b : Cell) (u : ℝ≥0) {f : (State g × Noise g) × Noise g → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ((D.initial ω, fun k => truncatePath u (scalarDriver D a k ω)),
        fun k => futurePath u (scalarDriver D a k ω)) ∂P) =
      ∫⁻ ω, ∫⁻ ξ, f ((D.initial ω, fun k => truncatePath u (scalarDriver D a k ω)),
        fun k => scalarDriver D b k ξ) ∂P ∂P := by
  let X := D.initial
  let Y (ω : Ω) (k : Fin g) := truncatePath u (scalarDriver D a k ω)
  let Z (ω : Ω) (k : Fin g) := futurePath u (scalarDriver D a k ω)
  let W (ω : Ω) (k : Fin g) := scalarDriver D b k ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.2 fun k =>
    (measurable_pastPath u).comp_aemeasurable (aemeasurable_lift_real (hB a k).aemeasurable)
  have hZ : AEMeasurable Z P := aemeasurable_pi_iff.2 fun k =>
    (measurable_futurePath u).comp_aemeasurable (aemeasurable_lift_real (hB a k).aemeasurable)
  have hW : AEMeasurable W P := scalarArray_AEMeasurable (hB b)
  have hPair : IndepFun X (fun ω => (Y ω, Z ω)) P := by
    have h := initial_indep_scalarDriver hind (aemeasurable_packDriver hI hB hE hM) a
    exact h.comp measurable_id ((measurable_pi_iff.2 fun k =>
      (measurable_pastPath u).comp (measurable_pi_apply k)).prodMk
      (measurable_pi_iff.2 fun k => (measurable_futurePath u).comp (measurable_pi_apply k)))
  obtain ⟨hi, he⟩ := vectorBrownian_markov hind hB a b u
  have hXYZ := indepFun_prod_assoc hI.aemeasurable hY hZ hPair hi.symm
  exact lintegral_replace_independent P (hI.aemeasurable.prodMk hY) hZ hW hXYZ he hf

private lemma vectorize_future (u v : ℝ≥0) (w : Noise g) :
    vectorize (fun k => futurePath u (w k)) v = vectorize w (u + v) - vectorize w u := by
  apply (WithLp.equiv 2 _).injective
  funext k
  rfl

private lemma measurable_integrated_rate {Y : Type*} [MeasurableSpace Y]
    {r : Y → ℝ → ℝ} (hr : Measurable (Function.uncurry r)) :
    Measurable (fun p : Y × ℝ≥0 => ∫ s in (0 : ℝ)..(p.2 : ℝ), r p.1 s) := by
  let h : (Y × ℝ≥0) × ℝ → ℝ := fun p =>
    if p.2 ∈ Ioc (0 : ℝ) (p.1.2 : ℝ) then r p.1.1 p.2 else 0
  have hz : Measurable (fun p : (Y × ℝ≥0) × ℝ => r p.1.1 p.2) :=
    hr.comp (measurable_fst.fst.prodMk measurable_snd)
  have hs : MeasurableSet {p : (Y × ℝ≥0) × ℝ | p.2 ∈ Ioc (0 : ℝ) (p.1.2 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst.snd))
  have hm : Measurable h := hz.ite hs measurable_const
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hi.measurable using 1
  funext p
  let f := r p.1
  have he : (fun s => h (p, s)) = (Ioc (0 : ℝ) (p.2 : ℝ)).indicator f := by
    funext u
    by_cases hu : u ∈ Ioc (0 : ℝ) (p.2 : ℝ)
    · rw [indicator_of_mem hu]
      exact ite_eq_left hu
    · rw [indicator_of_notMem hu]
      exact ite_eq_right hu
  rw [he, integral_indicator measurableSet_Ioc]
  exact intervalIntegral.integral_of_le p.2.2

private noncomputable def integrated_rate {g : ℕ} (b : Rate g) (s T : ℝ≥0)
    (x : C(ℝ≥0, State g)) : ℝ :=
  ∫ r in (0 : ℝ)..(T : ℝ), rateAlong b s x r

private lemma measurable_integratedRate {g : ℕ} {b : Rate g}
    (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) => integrated_rate b p.1 p.2.1 p.2.2) := by
  let r (q : ℝ≥0 × C(ℝ≥0, State g)) := rateAlong b q.1 q.2
  have hr : Measurable (Function.uncurry r) := measurable_rateAlong hb
  exact (measurable_integrated_rate hr).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst)

private noncomputable def generationPayoff {g : ℕ} (b d : Rate g) (f : State g → ℝ≥0∞)
    (m : ℕ) (s T : ℝ≥0) (x : C(ℝ≥0, State g)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(integrated_rate (b + d) s T x)) *
    (integrated_rate b s T x ^ m / (m.factorial : ℝ))) * f (x T)

private lemma measurable_generationPayoff {g : ℕ} {b d : Rate g} {f : State g → ℝ≥0∞}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hf : Measurable f) (m : ℕ) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) =>
      generationPayoff b d f m p.1 p.2.1 p.2.2) := by
  have hR : Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) =>
      integrated_rate (b + d) p.1 p.2.1 p.2.2) := measurable_integratedRate (hb.add hd)
  have hB := measurable_integratedRate hb
  have hEv : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun f => f.continuous)
      ContinuousMap.measurable_eval
  exact (((Real.measurable_exp.comp hR.neg).mul ((hB.pow_const m).div_const _)).ennreal_ofReal).mul
    (hf.comp (hEv.comp measurable_snd))

private noncomputable def divisionPrefactor {g : ℕ} (b d : Rate g) (s u : ℝ≥0)
    (x : C(ℝ≥0, State g)) : ℝ≥0∞ :=
  ENNReal.ofReal (b (s + u) (x u) * Real.exp (-(integrated_rate (b + d) s u x)))

private lemma measurable_divisionPrefactor {g : ℕ} {b d : Rate g}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d)) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) => divisionPrefactor b d p.1 p.2.1 p.2.2) := by
  have hev : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun f => f.continuous)
      ContinuousMap.measurable_eval
  have hB : Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) => b (p.1 + p.2.1) (p.2.2 p.2.1)) :=
    hb.comp ((measurable_fst.add measurable_snd.fst).prodMk (hev.comp measurable_snd))
  have hExp := Real.measurable_exp.comp (measurable_integratedRate (b := b + d) (hb.add hd)).neg
  exact (hB.mul hExp).ennreal_ofReal

attribute [local irreducible] generationPayoff divisionPrefactor stagePath

private def shiftPath {g : ℕ} (u : ℝ≥0) (x : C(ℝ≥0, State g)) : C(ℝ≥0, State g) :=
  ⟨fun v => x (u + v), x.continuous.comp (continuous_const.add continuous_id)⟩

private lemma measurable_shiftPath {g : ℕ} (x : C(ℝ≥0, State g)) :
    Measurable (fun u => shiftPath u x) :=
  ContinuousMap.measurable_iff_eval.2 fun v =>
    x.continuous.measurable.comp (measurable_id.add_const v)

private lemma integratedRate_shift {g : ℕ} (b : Rate g) (s T u : ℝ≥0) (hu : u ≤ T)
    (x : C(ℝ≥0, State g)) : integrated_rate b (s + u) (T - u) (shiftPath u x) =
      ∫ r in (u : ℝ)..(T : ℝ), rateAlong b s x r := by
  have ht : (u : ℝ) + ((T - u : ℝ≥0) : ℝ) = (T : ℝ) := by
    rw [← NNReal.coe_add, add_tsub_cancel_of_le hu]
  have h0 : (u : ℝ) + 0 = (u : ℝ) := add_zero _
  have he := intervalIntegral.integral_comp_add_left (rateAlong b s x) (a := 0)
    (b := ((T - u : ℝ≥0) : ℝ)) (u : ℝ)
  rw [h0, ht] at he
  rw [← he]
  unfold integrated_rate
  apply intervalIntegral.integral_congr_Ioo_of_le (T - u).2
  intro r hr
  have hto : ((u : ℝ) + r).toNNReal = u + r.toNNReal :=
    toNNReal_add_coe hr.1.le u
  change b ((s + u) + r.toNNReal) (x (u + r.toNNReal)) =
    b (s + ((u : ℝ) + r).toNNReal) (x ((u : ℝ) + r).toNNReal)
  rw [hto, add_assoc]

set_option maxHeartbeats 800000 in
-- The proof elaborates the measurable integrands and both iterated integrals.
private lemma pathwise_renewal_generation {g : ℕ} {b d : Rate g}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {C : ℝ} (hb0 : ∀ t x, 0 ≤ b t x) (hd0 : ∀ t x, 0 ≤ d t x)
    (hbd : ∀ t x, b t x + d t x ≤ C) (f : State g → ℝ≥0∞)
    (s T : ℝ≥0) (x : C(ℝ≥0, State g)) (m : ℕ) :
    (∫⁻ r in Ioc (0 : ℝ) (T : ℝ), divisionPrefactor b d s r.toNNReal x *
      generationPayoff b d f m (s + r.toNNReal) (T - r.toNNReal) (shiftPath r.toNNReal x)) =
      generationPayoff b d f (m + 1) s T x := by
  let c := f (x T)
  let k (r : ℝ≥0) := divisionPrefactor b d s r x *
    generationPayoff b d (fun _ => 1) m (s + r) (T - r) (shiftPath r x)
  have hDarg : Measurable (fun r : ℝ≥0 => (s, r, x)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hMarg : Measurable (fun r : ℝ≥0 => (s + r, T - r, shiftPath r x)) :=
    (measurable_const.add measurable_id).prodMk
      ((measurable_const.sub measurable_id).prodMk (measurable_shiftPath x))
  have hD : Measurable (fun r : ℝ≥0 => divisionPrefactor b d s r x) :=
    (measurable_divisionPrefactor hb hd).comp hDarg
  have hf : Measurable (fun _ : State g => (1 : ℝ≥0∞)) := measurable_const
  have hM' := (measurable_generationPayoff (b := b) (d := d) hb hd hf m).comp hMarg
  have hM : Measurable (fun r : ℝ≥0 =>
      generationPayoff b d (fun _ => 1) m (s + r) (T - r) (shiftPath r x)) := by
    convert hM' using 1
    funext r
    rfl
  have hk : Measurable (fun r : ℝ => k r.toNNReal) :=
    (hD.mul hM).comp measurable_real_toNNReal
  have he (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) : r.toNNReal ≤ T := by
    have hr' : (r.toNNReal : ℝ) ≤ (T : ℝ) := (Real.coe_toNNReal _ hr.1.le).trans_le hr.2
    exact_mod_cast hr'
  have hm (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (T : ℝ)) :
      shiftPath r.toNNReal x (T - r.toNNReal) = x T :=
    congrArg (fun u => x u) (add_tsub_cancel_of_le (he r hr))
  calc
    _ = ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), c * k r.toNNReal := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change divisionPrefactor b d s r.toNNReal x * generationPayoff b d f m
          (s + r.toNNReal) (T - r.toNNReal) (shiftPath r.toNNReal x) = c * k r.toNNReal
      simp only [k, generationPayoff, hm r hr, mul_one, c]
      ac_rfl
    _ = c * ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), k r.toNNReal := lintegral_const_mul c hk
    _ = _ := by
      let B := rateAlong b s x
      let D := rateAlong d s x
      have hb' : Measurable B := (measurable_rateAlong hb).comp
        ((measurable_const (a := (s, x))).prodMk measurable_id)
      have hd' : Measurable D := (measurable_rateAlong hd).comp
        ((measurable_const (a := (s, x))).prodMk measurable_id)
      have hR : rateAlong (b + d) s x = fun r => B r + D r := by
        funext r
        rfl
      have hlin := lintegral_renewal_generation T.2 hb' hd'
        (fun r => hb0 (s + r.toNNReal) (x r.toNNReal))
        (fun r => hd0 (s + r.toNNReal) (x r.toNNReal))
        (fun r => hbd (s + r.toNNReal) (x r.toNNReal)) m
      have hin : (∫⁻ r in Ioc (0 : ℝ) (T : ℝ), k r.toNNReal) =
          ∫⁻ r in Ioc (0 : ℝ) (T : ℝ),
            ENNReal.ofReal (B r * Real.exp (-(∫ v in (0 : ℝ)..r, B v + D v))) *
            ENNReal.ofReal (Real.exp (-(∫ v in r..(T : ℝ), B v + D v)) *
              ((∫ v in r..(T : ℝ), B v) ^ m / (m.factorial : ℝ))) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp only [k]
        simp only [divisionPrefactor, generationPayoff, mul_one]
        rw [integratedRate_shift (b + d) s T _ (he r hr) x,
          integratedRate_shift b s T _ (he r hr) x]
        change ENNReal.ofReal (B r * Real.exp (-(∫ v in (0 : ℝ)..(r.toNNReal : ℝ),
          rateAlong (b + d) s x v))) * _ = _
        rw [Real.coe_toNNReal r hr.1.le, hR]
      rw [hin]
      calc
        _ = c * ENNReal.ofReal (Real.exp (-(∫ v in (0 : ℝ)..(T : ℝ), B v + D v)) *
          ((∫ v in (0 : ℝ)..(T : ℝ), B v) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
          congrArg (c * ·) hlin
        _ = _ := by
          unfold generationPayoff integrated_rate
          rw [hR]
          exact mul_comm ..

section Shift

variable {g : ℕ} {F : ℝ≥0 → State g → State g}
  (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
  (hK : ∀ t, LipschitzWith K (F t))
  (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)

private lemma stagePath_past (τ : ℝ) (s T u : ℝ≥0) (hu : u ≤ T) (y : State g) (w : Noise g) :
    stagePath hF K hK h0 τ s u (y, fun k => truncatePath u (w k)) =
      truncatePath u (stagePath hF K hK h0 τ s T (y, w)) := by
  apply stagePath_eqOn
  intro v hv
  have hw (t : ℝ≥0) (ht : t ≤ u) :
      vectorize (fun k => truncatePath u (w k)) t = vectorize w t := by
    apply (WithLp.equiv 2 _).injective
    funext k
    change (truncatePath u (w k)) t = w k t
    rw [truncatePath_apply, min_eq_left ht]
  have he : forcedPath τ y (fun k => truncatePath u (w k)) v = forcedPath τ y w v := by
    change y + Real.sqrt τ • (vectorize (fun k => truncatePath u (w k)) v -
      vectorize (fun k => truncatePath u (w k)) 0) = _
    rw [hw v hv, hw 0 zero_le]
    rfl
  rw [he]
  exact stagePath_eq hF K hK h0 τ s T (y, w) v (hv.trans hu)

private lemma stagePath_future (τ : ℝ) (s T u : ℝ≥0) (hu : u ≤ T) (y : State g) (w : Noise g) :
    let X := stagePath hF K hK h0 τ s T (y, w)
    ∀ v ≤ T - u, stagePath hF K hK h0 τ (s + u) (T - u)
        (X u, fun k => futurePath u (w k)) v = X (u + v) := by
  let X := stagePath hF K hK h0 τ s T (y, w)
  let Y : C(ℝ≥0, State g) := ⟨fun v => X (u + v),
    X.continuous.comp (continuous_const.add continuous_id)⟩
  have hE (v : ℝ≥0) (hv : v ≤ T - u) :
      Y v = forcedPath τ (X u) (fun k => futurePath u (w k)) v +
        ∫ r in (0 : ℝ)..(v : ℝ), F ((s + u) + r.toNNReal) (Y r.toNNReal) := by
    have ht : u + v ≤ T := (add_le_add_right hv u).trans_eq (add_tsub_cancel_of_le hu)
    have he := solution_shift hF K hK h0 s T u v X (forcedPath τ y w) ht
      (stagePath_eq hF K hK h0 τ s T (y, w))
    have hnoise : forcedPath τ y w (u + v) - forcedPath τ y w u =
        Real.sqrt τ • (vectorize (fun k => futurePath u (w k)) v -
          vectorize (fun k => futurePath u (w k)) 0) := by
      change (y + Real.sqrt τ • (vectorize w (u + v) - vectorize w 0)) -
        (y + Real.sqrt τ • (vectorize w u - vectorize w 0)) = _
      rw [vectorize_future, vectorize_future, add_zero, sub_self, sub_zero,
        add_sub_add_left_eq_sub, ← smul_sub]
      congr 1
      abel
    change X (u + v) = (X u + Real.sqrt τ • (vectorize (fun k => futurePath u (w k)) v -
        vectorize (fun k => futurePath u (w k)) 0)) +
      ∫ r in (0 : ℝ)..(v : ℝ), F ((s + u) + r.toNNReal) (X (u + r.toNNReal))
    rw [he, hnoise]
  dsimp only
  intro v hv
  have hY := stagePath_eqOn hF K hK h0 τ (s + u) (T - u)
    (X u, fun k => futurePath u (w k)) Y hE
  change stagePath hF K hK h0 τ (s + u) (T - u) (X u, fun k => futurePath u (w k)) v = _
  rw [hY, truncatePath_apply, min_eq_left hv]
  rfl

private noncomputable def generationMoment (τ : ℝ) (ν : Measure (Noise g))
    (b d : Rate g) (f : State g → ℝ≥0∞) (m : ℕ) (s T : ℝ≥0) (y : State g) : ℝ≥0∞ :=
  ∫⁻ w, generationPayoff b d f m s T (stagePath hF K hK h0 τ s T (y, w)) ∂ν

private lemma measurable_generationMoment (τ : ℝ) (ν : Measure (Noise g)) [SFinite ν]
    {b d : Rate g} (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {f : State g → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × State g => generationMoment hF K hK h0 τ ν b d f m
      p.1 p.2.1 p.2.2) := by
  let Q := ℝ≥0 × ℝ≥0 × State g
  have hp : Measurable (fun p : Q × Noise g => stagePath hF K hK h0 τ p.1.1 p.1.2.1
      (p.1.2.2, p.2)) :=
    (measurable_stagePath hF K hK h0 τ).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  let e (p : Q × Noise g) := (p.1.1, p.1.2.1, stagePath hF K hK h0 τ p.1.1 p.1.2.1 (p.1.2.2, p.2))
  have he : Measurable e := measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hp)
  have hm := (measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m).comp he
  unfold generationMoment
  exact hm.lintegral_prod_right'

private lemma generationMoment_eq_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {w : Ω → Noise g} (hw : AEMeasurable w P) (τ : ℝ) {b d : Rate g}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {f : State g → ℝ≥0∞} (hf : Measurable f) (m : ℕ) (s T : ℝ≥0) (y : State g) :
    generationMoment hF K hK h0 τ (P.map w) b d f m s T y =
      ∫⁻ ω, generationPayoff b d f m s T (stagePath hF K hK h0 τ s T (y, w ω)) ∂P := by
  refine lintegral_map' (g := w) ?_ hw
  have hm : Measurable (fun w : Noise g => stagePath hF K hK h0 τ s T (y, w)) :=
    (measurable_stagePath hF K hK h0 τ).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  exact ((measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m).comp
    (measurable_const.prodMk (measurable_const.prodMk hm))).aemeasurable

private lemma integrated_rate_eq_of_prefix {g : ℕ} (b : Rate g) (s T : ℝ≥0)
    {x y : C(ℝ≥0, State g)} (h : ∀ u ≤ T, x u = y u) :
    integrated_rate b s T x = integrated_rate b s T y :=
  integratedIntensity_eq_of_prefix b s T h T le_rfl

private lemma generationPayoff_eq_of_prefix {g : ℕ} (b d : Rate g) (f : State g → ℝ≥0∞)
    (m : ℕ) (s T : ℝ≥0) {x y : C(ℝ≥0, State g)} (h : ∀ u ≤ T, x u = y u) :
    generationPayoff b d f m s T x = generationPayoff b d f m s T y := by
  rw [generationPayoff, generationPayoff, integrated_rate_eq_of_prefix b s T h,
    integrated_rate_eq_of_prefix (b + d) s T h, h T le_rfl]

private lemma divisionPrefactor_eq_of_prefix {g : ℕ} (b d : Rate g) (s T : ℝ≥0)
    {x y : C(ℝ≥0, State g)} (h : ∀ u ≤ T, x u = y u) :
    divisionPrefactor b d s T x = divisionPrefactor b d s T y := by
  rw [divisionPrefactor, divisionPrefactor, integrated_rate_eq_of_prefix (b + d) s T h, h T le_rfl]

set_option maxHeartbeats 1000000 in
-- The proof elaborates the measurable integrands and both iterated integrals.
private lemma generationMoment_renewal_at {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (a c : Cell) (τ : ℝ) {b d : Rate g} (hb : Measurable (Function.uncurry b))
    (hd : Measurable (Function.uncurry d)) {f : State g → ℝ≥0∞} (hf : Measurable f)
    (s T u : ℝ≥0) (hu : u ≤ T) (y : State g) (m : ℕ) :
    let X (ω : Ω) := stagePath hF K hK h0 τ s T (y, fun k => scalarDriver D a k ω)
    let ν := P.map (fun ω k => scalarDriver D c k ω)
    (∫⁻ ω, divisionPrefactor b d s u (X ω) *
      generationPayoff b d f m (s + u) (T - u) (shiftPath u (X ω)) ∂P) =
      ∫⁻ ω, divisionPrefactor b d s u (X ω) *
        generationMoment hF K hK h0 τ ν b d f m (s + u) (T - u) (X ω u) ∂P := by
  let X (ω : Ω) := stagePath hF K hK h0 τ s T (y, fun k => scalarDriver D a k ω)
  let ν := P.map (fun ω k => scalarDriver D c k ω)
  let J := (State g × Noise g) × Noise g
  let S (p : J) := stagePath hF K hK h0 τ s u (y, p.1.2)
  let W (p : J) := stagePath hF K hK h0 τ (s + u) (T - u) (S p u, p.2)
  let k (p : J) := divisionPrefactor b d s u (S p) *
    generationPayoff b d f m (s + u) (T - u) (W p)
  have hS : Measurable S := (measurable_stagePath hF K hK h0 τ).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_fst.snd)))
  have hW : Measurable W := (measurable_stagePath hF K hK h0 τ).comp
    (measurable_const.prodMk (measurable_const.prodMk
      (((ContinuousMap.measurable_eval u).comp hS).prodMk measurable_snd)))
  have hSArg : Measurable (fun p : J => (s, u, S p)) :=
    measurable_const.prodMk (measurable_const.prodMk hS)
  have hWArg : Measurable (fun p : J => (s + u, T - u, W p)) :=
    measurable_const.prodMk (measurable_const.prodMk hW)
  have hK₁ := (measurable_divisionPrefactor (b := b) (d := d) hb hd).comp hSArg
  have hK₂ := (measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m).comp hWArg
  have hk : Measurable k := hK₁.mul hK₂
  let B (ω : Ω) (j : Fin g) := scalarDriver D a j ω
  let past (ω : Ω) := (D.initial ω, fun j => truncatePath u (B ω j))
  let future (ω : Ω) (j : Fin g) := futurePath u (B ω j)
  let fresh (ω : Ω) (j : Fin g) := scalarDriver D c j ω
  have hSp (ω ξ : Ω) (v : ℝ≥0) (hv : v ≤ u) : S (past ω, fresh ξ) v = X ω v := by
    change stagePath hF K hK h0 τ s u (y, fun j => truncatePath u (B ω j)) v = X ω v
    rw [stagePath_past hF K hK h0 τ s T u hu y (B ω), truncatePath_apply, min_eq_left hv]
  have hSfix (ω : Ω) (v : ℝ≥0) (hv : v ≤ u) : S (past ω, future ω) v = X ω v := by
    exact hSp ω ω v hv
  have hWfix (ω : Ω) (v : ℝ≥0) (hv : v ≤ T - u) :
      W (past ω, future ω) v = shiftPath u (X ω) v := by
    change stagePath hF K hK h0 τ (s + u) (T - u) (S (past ω, future ω) u, future ω) v = _
    rw [hSfix ω u le_rfl]
    exact stagePath_future hF K hK h0 τ s T u hu y (B ω) v hv
  change (∫⁻ ω, divisionPrefactor b d s u (X ω) *
      generationPayoff b d f m (s + u) (T - u) (shiftPath u (X ω)) ∂P) = _
  calc
    _ = ∫⁻ ω, k (past ω, future ω) ∂P := by
      apply lintegral_congr
      intro ω
      unfold k
      rw [divisionPrefactor_eq_of_prefix b d s u (hSfix ω),
        generationPayoff_eq_of_prefix b d f m (s + u) (T - u) (hWfix ω)]
    _ = ∫⁻ ω, ∫⁻ ξ, k (past ω, fresh ξ) ∂P ∂P :=
      driver_future_average P hI hind hB hE hM a c u hk
    _ = _ := by
      apply lintegral_congr
      intro ω
      have he (ξ : Ω) : k (past ω, fresh ξ) = divisionPrefactor b d s u (X ω) *
          generationPayoff b d f m (s + u) (T - u)
            (stagePath hF K hK h0 τ (s + u) (T - u) (X ω u, fresh ξ)) := by
        unfold k
        rw [divisionPrefactor_eq_of_prefix b d s u (hSp ω ξ)]
        unfold W
        rw [hSp ω ξ u le_rfl]
      simp_rw [he]
      have hW' : AEMeasurable fresh P := scalarArray_AEMeasurable (hB c)
      have ha : Measurable (fun z : Noise g => (s + u, T - u, X ω u, z)) :=
        measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hs : Measurable (fun z : Noise g =>
          stagePath hF K hK h0 τ (s + u) (T - u) (X ω u, z)) :=
        (measurable_stagePath hF K hK h0 τ).comp ha
      have ht : Measurable (fun z : Noise g => (s + u, T - u,
          stagePath hF K hK h0 τ (s + u) (T - u) (X ω u, z))) :=
        measurable_const.prodMk (measurable_const.prodMk hs)
      have hphi : AEMeasurable (fun ξ => generationPayoff b d f m (s + u) (T - u)
          (stagePath hF K hK h0 τ (s + u) (T - u) (X ω u, fresh ξ))) P :=
        ((measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m).comp ht)
          |>.comp_aemeasurable hW'
      rw [lintegral_const_mul'' _ hphi]
      exact congrArg (divisionPrefactor b d s u (X ω) * ·)
        (generationMoment_eq_sample hF K hK h0 P hW' τ hb hd hf m (s + u) (T - u) (X ω u)).symm

private lemma measurable_shiftPath_joint {g : ℕ} :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => shiftPath p.1 p.2) := by
  have hEv : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun f => f.continuous)
      ContinuousMap.measurable_eval
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  exact hEv.comp ((measurable_fst.add_const u).prodMk measurable_snd)

set_option maxHeartbeats 1200000 in
-- The proof elaborates the measurable integrands and both iterated integrals.
private lemma generationMoment_renewal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (a : Cell) (τ : ℝ) {b d : Rate g} (hb : Measurable (Function.uncurry b))
    (hd : Measurable (Function.uncurry d)) {C : ℝ}
    (hb0 : ∀ t x, 0 ≤ b t x) (hd0 : ∀ t x, 0 ≤ d t x) (hbd : ∀ t x, b t x + d t x ≤ C)
    {f : State g → ℝ≥0∞} (hf : Measurable f) (s T : ℝ≥0) (y : State g) (m : ℕ) :
    let w (ω : Ω) (k : Fin g) := scalarDriver D a k ω
    let X (ω : Ω) := stagePath hF K hK h0 τ s T (y,w ω)
    let ν := P.map w
    generationMoment hF K hK h0 τ ν b d f (m + 1) s T y = ∫⁻ ω,
      ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), divisionPrefactor b d s r.toNNReal (X ω) *
        generationMoment hF K hK h0 τ ν b d f m (s + r.toNNReal) (T - r.toNNReal)
          (X ω r.toNNReal) ∂volume ∂P := by
  let w (ω : Ω) (k : Fin g) := scalarDriver D a k ω
  let X (ω : Ω) := stagePath hF K hK h0 τ s T (y,w ω)
  let ν := P.map w
  let Q := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  let k₀ (ω : Ω) (r : ℝ) := divisionPrefactor b d s r.toNNReal (X ω) *
    generationPayoff b d f m (s + r.toNNReal) (T - r.toNNReal) (shiftPath r.toNNReal (X ω))
  let k₁ (ω : Ω) (r : ℝ) := divisionPrefactor b d s r.toNNReal (X ω) *
    generationMoment hF K hK h0 τ ν b d f m (s + r.toNNReal) (T - r.toNNReal) (X ω r.toNNReal)
  have hw : AEMeasurable w P := scalarArray_AEMeasurable (hB a)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hw).mpr inferInstance
  have hmX : Measurable (fun w : Noise g => stagePath hF K hK h0 τ s T (y,w)) :=
    (measurable_stagePath hF K hK h0 τ).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hX : AEMeasurable X P := hmX.comp_aemeasurable hw
  have hXa : AEMeasurable (fun p : Ω × ℝ => X p.1) (P.prod Q) := hX.comp_fst
  have hr : AEMeasurable (fun p : Ω × ℝ => p.2.toNNReal) (P.prod Q) :=
    (measurable_real_toNNReal.comp measurable_snd).aemeasurable
  have hs : AEMeasurable (fun p : Ω × ℝ => s + p.2.toNNReal) (P.prod Q) :=
    aemeasurable_const.add hr
  have ht : AEMeasurable (fun p : Ω × ℝ => T - p.2.toNNReal) (P.prod Q) :=
    aemeasurable_const.sub hr
  have hpf : AEMeasurable (fun p : Ω × ℝ => divisionPrefactor b d s p.2.toNNReal (X p.1))
      (P.prod Q) := (measurable_divisionPrefactor hb hd).comp_aemeasurable
    (aemeasurable_const.prodMk (hr.prodMk hXa))
  have hsh : AEMeasurable (fun p : Ω × ℝ => shiftPath p.2.toNNReal (X p.1)) (P.prod Q) :=
    measurable_shiftPath_joint.comp_aemeasurable (hr.prodMk hXa)
  have hEv : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun v => v.continuous)
      ContinuousMap.measurable_eval
  have hea : AEMeasurable (fun p : Ω × ℝ => (s + p.2.toNNReal, T - p.2.toNNReal,
      shiftPath p.2.toNNReal (X p.1))) (P.prod Q) := hs.prodMk (ht.prodMk hsh)
  have hpay := measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m
  have hm₀ := hpay.comp_aemeasurable hea
  have hk₀ : AEMeasurable (Function.uncurry k₀) (P.prod Q) := hpf.mul hm₀
  have hk₁ : AEMeasurable (Function.uncurry k₁) (P.prod Q) := hpf.mul
    ((measurable_generationMoment hF K hK h0 τ ν hb hd hf m).comp_aemeasurable
      (hs.prodMk (ht.prodMk (hEv.comp_aemeasurable (hr.prodMk hXa)))))
  change generationMoment hF K hK h0 τ ν b d f (m + 1) s T y = ∫⁻ ω, ∫⁻ r, k₁ ω r ∂Q ∂P
  rw [generationMoment_eq_sample hF K hK h0 P hw τ hb hd hf (m + 1) s T y]
  calc
    _ = ∫⁻ ω, ∫⁻ r, k₀ ω r ∂Q ∂P := by
      apply lintegral_congr
      intro ω
      exact (pathwise_renewal_generation hb hd hb0 hd0 hbd f s T (X ω) m).symm
    _ = ∫⁻ r, ∫⁻ ω, k₀ ω r ∂P ∂Q := lintegral_lintegral_swap hk₀
    _ = ∫⁻ r, ∫⁻ ω, k₁ ω r ∂P ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (T : ℝ)))] with r hr'
      have hrt : r.toNNReal ≤ T := by
        have h : (r.toNNReal : ℝ) ≤ (T : ℝ) := (Real.coe_toNNReal _ hr'.1.le).trans_le hr'.2
        exact_mod_cast h
      exact generationMoment_renewal_at hF K hK h0 P hI hind hB hE hM a a τ hb hd hf
        s T r.toNNReal hrt y m
    _ = _ := (lintegral_lintegral_swap hk₁).symm

private lemma generationMoment_initial_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (a : Cell) (τ : ℝ) {b d : Rate g} (hb : Measurable (Function.uncurry b))
    (hd : Measurable (Function.uncurry d)) {f : State g → ℝ≥0∞} (hf : Measurable f)
    (s T : ℝ≥0) (m : ℕ) :
    let w (ω : Ω) (k : Fin g) := scalarDriver D a k ω
    let ν := P.map w
    (∫⁻ y, generationMoment hF K hK h0 τ ν b d f m s T y ∂μ₀) =
      ∫⁻ ω, generationPayoff b d f m s T (stagePath hF K hK h0 τ s T (D.initial ω, w ω)) ∂P := by
  let w (ω : Ω) (k : Fin g) := scalarDriver D a k ω
  let ν := P.map w
  let k (p : State g × Noise g) := generationPayoff b d f m s T
    (stagePath hF K hK h0 τ s T p)
  have hw : AEMeasurable w P := scalarArray_AEMeasurable (hB a)
  have hSArg : Measurable (fun p : State g × Noise g => (s,T,p)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hS := (measurable_stagePath hF K hK h0 τ).comp hSArg
  have hKArg : Measurable (fun p : State g × Noise g => (s,T,stagePath hF K hK h0 τ s T p)) :=
    measurable_const.prodMk (measurable_const.prodMk hS)
  have hk : Measurable k :=
    (measurable_generationPayoff (b := b) (d := d) (f := f) hb hd hf m).comp hKArg
  have hi : IndepFun D.initial w P :=
    initial_indep_scalarDriver hind (aemeasurable_packDriver hI hB hE hM) a
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hw).mpr inferInstance
  have hl (y : State g) : generationMoment hF K hK h0 τ ν b d f m s T y =
      ∫⁻ ξ, k (y, w ξ) ∂P := generationMoment_eq_sample hF K hK h0 P hw τ hb hd hf m s T y
  have hm : Measurable (fun y => generationMoment hF K hK h0 τ ν b d f m s T y) := by
    exact (measurable_generationMoment hF K hK h0 τ ν hb hd hf m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫⁻ y, generationMoment hF K hK h0 τ ν b d f m s T y ∂μ₀) =
    ∫⁻ ω, k (D.initial ω, w ω) ∂P
  rw [← hI.map_eq, lintegral_map' hm.aemeasurable hI.aemeasurable]
  simp_rw [hl]
  exact (lintegral_replace_independent P hI.aemeasurable hw hw hi rfl hk).symm

private noncomputable def renewalPayoff (τ : ℝ) (ν : Measure (Noise g))
    (b d : Rate g) (f : State g → ℝ≥0∞) (m : ℕ) (s T : ℝ≥0)
    (x : C(ℝ≥0, State g)) : ℝ≥0∞ :=
  ∫⁻ r in Ioc (0 : ℝ) (T : ℝ), divisionPrefactor b d s r.toNNReal x *
    generationMoment hF K hK h0 τ ν b d f m (s + r.toNNReal) (T - r.toNNReal) (x r.toNNReal)

private lemma measurable_renewalPayoff (τ : ℝ) (ν : Measure (Noise g)) [SFinite ν]
    {b d : Rate g} (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {f : State g → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) => renewalPayoff hF K hK h0 τ ν b d f m
      p.1 p.2.1 p.2.2) := by
  classical
  let U := ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g)
  let s (p : U × ℝ) := p.1.1
  let T (p : U × ℝ) := p.1.2.1
  let x (p : U × ℝ) := p.1.2.2
  let r (p : U × ℝ) := p.2.toNNReal
  have hs : Measurable s := measurable_fst.fst
  have ht : Measurable T := measurable_fst.snd.fst
  have hx : Measurable x := measurable_fst.snd.snd
  have hr : Measurable r := measurable_real_toNNReal.comp measurable_snd
  have hEval : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => w.continuous)
      ContinuousMap.measurable_eval
  let a (p : U × ℝ) := divisionPrefactor b d (s p) (r p) (x p)
  let q (p : U × ℝ) := generationMoment hF K hK h0 τ ν b d f m (s p + r p) (T p - r p)
    (x p (r p))
  have ha : Measurable a := (measurable_divisionPrefactor (b := b) (d := d) hb hd).comp
    (hs.prodMk (hr.prodMk hx))
  have hqp : Measurable (fun p : U × ℝ => (s p + r p, T p - r p, x p (r p))) :=
    (hs.add hr).prodMk ((ht.sub hr).prodMk (hEval.comp (hr.prodMk hx)))
  have hq : Measurable q := (measurable_generationMoment hF K hK h0 τ ν hb hd hf m).comp hqp
  have hcut : MeasurableSet {p : U × ℝ | p.2 ∈ Ioc (0 : ℝ) (T p : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_subtype_coe.comp ht))
  have hprod : Measurable (fun p : U × ℝ =>
      if p.2 ∈ Ioc (0 : ℝ) (T p : ℝ) then a p * q p else 0) :=
    (ha.mul hq).ite hcut measurable_const
  have hm := hprod.lintegral_prod_right' (ν := volume)
  convert hm using 1
  funext p
  unfold renewalPayoff
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro u
  by_cases h : u ∈ Ioc (0 : ℝ) (p.2.1 : ℝ)
  · rw [indicator_of_mem h]
    exact (ite_eq_left h).symm
  · rw [indicator_of_notMem h]
    exact (ite_eq_right h).symm

private lemma generationMoment_renewal_eq {Ω : Type*} [MeasurableSpace Ω] (τ : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (a : Cell) {b d : Rate g} (hb : Measurable (Function.uncurry b))
    (hd : Measurable (Function.uncurry d)) {C : ℝ}
    (hb0 : ∀ t x, 0 ≤ b t x) (hd0 : ∀ t x, 0 ≤ d t x) (hbd : ∀ t x, b t x + d t x ≤ C)
    {f : State g → ℝ≥0∞} (hf : Measurable f) (s T : ℝ≥0) (y : State g) (m : ℕ) :
    let ν := P.map (fun ω k => scalarDriver D a k ω)
    generationMoment hF K hK h0 τ ν b d f (m + 1) s T y =
      ∫⁻ w, renewalPayoff hF K hK h0 τ ν b d f m s T
        (stagePath hF K hK h0 τ s T (y,w)) ∂ν := by
  let w (ω : Ω) (k : Fin g) := scalarDriver D a k ω
  let ν := P.map w
  have hw : AEMeasurable w P := scalarArray_AEMeasurable (hB a)
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hw).mpr inferInstance
  have hsArg : Measurable (fun w : Noise g => (s,T,y,w)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hs := (measurable_stagePath hF K hK h0 τ).comp hsArg
  have heArg : Measurable (fun w : Noise g => (s,T,stagePath hF K hK h0 τ s T (y,w))) :=
    measurable_const.prodMk (measurable_const.prodMk hs)
  have he : Measurable (fun w : Noise g => renewalPayoff hF K hK h0 τ ν b d f m s T
      (stagePath hF K hK h0 τ s T (y,w))) :=
    (measurable_renewalPayoff hF K hK h0 τ ν hb hd hf m).comp heArg
  change generationMoment hF K hK h0 τ ν b d f (m + 1) s T y =
    ∫⁻ w', renewalPayoff hF K hK h0 τ ν b d f m s T (stagePath hF K hK h0 τ s T (y,w')) ∂P.map w
  rw [lintegral_map' (g := w) he.aemeasurable hw]
  exact generationMoment_renewal hF K hK h0 P hI hind hB hE hM a τ hb hd hb0 hd0 hbd hf s T y m

end Shift

end RenewalKernel

section BirthLaw

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private abbrev Shape (g : ℕ) := ℝ≥0 × State g

private noncomputable def birthState (G : Genealogy g Ω) (a : Cell) (ω : Ω) : Shape g :=
  ((G.birth a ω).toNNReal, G.path a ω 0)

private lemma measurable_birthState (G : Genealogy g Ω) (a : Cell)
    (hb : Measurable (G.birth a)) (hx : Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1)) :
    Measurable (birthState G a) :=
  hb.ennreal_toNNReal.prodMk (hx.comp (measurable_const.prodMk measurable_id))

private noncomputable def birthLaw (P : Measure Ω) (G : Genealogy g Ω) (T : ℝ≥0) (a : Cell) :
    Measure (Shape g) :=
  (P.restrict {ω | G.birth a ω ≤ (T : ℝ≥0∞)}).map (birthState G a)

private lemma lintegral_birthLaw (P : Measure Ω) (G : Genealogy g Ω) (T : ℝ≥0) (a : Cell)
    (hb : Measurable (G.birth a)) (hx : Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1))
    {f : Shape g → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂birthLaw P G T a) = ∫⁻ ω,
      {ω | G.birth a ω ≤ (T : ℝ≥0∞)}.indicator (fun ω => f (birthState G a ω)) ω ∂P := by
  rw [birthLaw, lintegral_map hf (measurable_birthState G a hb hx),
    lintegral_indicator (measurableSet_le hb measurable_const)]

private lemma root_birthLaw_eq {P : Measure Ω} {G : Genealogy g Ω} {D : Drivers g Ω}
    {μ₀ : Measure (State g)} (T : ℝ≥0) (hI : HasLaw D.initial μ₀ P)
    (h0 : ∀ᵐ ω ∂P, G.birth [] ω = 0 ∧ G.path [] ω 0 = D.initial ω) :
    birthLaw P G T [] = μ₀.map (fun x => ((0 : ℝ≥0),x)) := by
  have hborn : {ω | G.birth [] ω ≤ (T : ℝ≥0∞)} =ᵐ[P] univ := by
    filter_upwards [h0] with ω hω
    simp [hω.1]
  have he : birthState G [] =ᵐ[P] fun ω => ((0 : ℝ≥0), D.initial ω) := by
    filter_upwards [h0] with ω hω
    simp [birthState, hω.1, hω.2]
  have hset : P.restrict {ω | G.birth [] ω ≤ (T : ℝ≥0∞)} = P :=
    (Measure.restrict_congr_set hborn).trans (Measure.restrict_univ)
  rw [birthLaw, hset, Measure.map_congr he, ← hI.map_eq]
  have hm : Measurable (fun x : State g => ((0 : ℝ≥0), x)) :=
    measurable_const.prodMk measurable_id
  exact (hm.aemeasurable.map_map_of_aemeasurable hI.aemeasurable).symm

end BirthLaw

section WeightedMeasure

variable {g : ℕ} {Ω : Type*} (G : Genealogy g Ω) (ω : Ω) [MeasurableSpace Ω]

private abbrev MeasData (G : Genealogy g Ω) := GenealogyMeasurable G

private lemma measurable_reweightedEmpirical (t : ℝ≥0) (hm : MeasData G) :
    Measurable (reweightedEmpirical G t) :=
  measurable_weightedEmpirical (fun a => (2 : ℝ≥0∞)⁻¹ ^ a.length) t hm

omit [MeasurableSpace Ω] in
private lemma regroup (t : ℝ≥0) (s : Set (State g)) (hs : MeasurableSet s) :
    (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ m) * generationMeasure G t ω m s) =
      reweightedEmpirical G t ω s := by
  classical
  simp only [generationMeasure, reweightedEmpirical, Measure.sum_apply _ hs,
    apply_ite (fun μ : Measure (State g) => μ s), zero_apply, smul_apply, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single a.length]
  · by_cases ha : Alive G t ω a <;> simp [ha]
  · intro n hn
    simp [Ne.symm hn]

private lemma intensity_eq_bind (P : Measure Ω) (t : ℝ≥0) (hm : MeasData G) :
    reweightedIntensity P G t = P.bind (reweightedEmpirical G t) := by
  ext s hs
  have hgen (m : ℕ) : Measurable (fun ω => generationMeasure G t ω m s) :=
    (Measure.measurable_coe hs).comp (measurable_generationMeasure (G := G) t m hm)
  simp only [reweightedIntensity, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  have hInt (m : ℕ) : intensity P G t (m : ℤ) s = ∫⁻ ω, generationMeasure G t ω m s ∂P := by
    rw [intensity, ite_eq_right (by omega : ¬ (m : ℤ) < 0), Int.toNat_natCast]
    exact Measure.bind_apply hs (measurable_generationMeasure (G := G) t m hm).aemeasurable
  simp_rw [hInt, ← lintegral_const_mul _ (hgen _)]
  have hi (m : ℕ) : AEMeasurable
      (fun ω => ((2 : ℝ≥0∞)⁻¹ ^ m) * generationMeasure G t ω m s) P :=
    (measurable_const.mul (hgen m)).aemeasurable
  rw [← lintegral_tsum hi,
    Measure.bind_apply hs (measurable_reweightedEmpirical G t hm).aemeasurable]
  exact lintegral_congr fun ω' => regroup G ω' t s hs

end WeightedMeasure

section SummingGenerations

private lemma generation_mass_tsum (m : ℕ) (v : ℝ≥0∞) :
    (∑' a : (fun a : Cell => a.length) ⁻¹' {m}, ((2 : ℝ≥0∞)⁻¹ ^ a.1.length) * v) = v := by
  classical
  let e : ((fun a : Cell => a.length) ⁻¹' {m} : Set Cell) ≃ (Fin m → Bool) :=
    Equiv.vectorEquivFin Bool m
  have hsum : (∑' a : (fun a : Cell => a.length) ⁻¹' {m}, ((2 : ℝ≥0∞)⁻¹ ^ a.1.length) * v) =
      ∑' _ : Fin m → Bool, ((2 : ℝ≥0∞)⁻¹ ^ m) * v := by
    calc
      _ = ∑' _ : (fun a : Cell => a.length) ⁻¹' {m}, ((2 : ℝ≥0∞)⁻¹ ^ m) * v := by
        apply tsum_congr
        intro a
        have ha : a.1.length = m := a.2
        rw [ha]
      _ = _ := e.tsum_eq (fun _ => ((2 : ℝ≥0∞)⁻¹ ^ m) * v)
  rw [hsum, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [h2, one_pow, one_mul]

private noncomputable def generationWeight (m : ℕ) (B D : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(B + D)) * (B ^ m / (m.factorial : ℝ)))

private lemma generationWeight_le_one {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (m : ℕ) :
    generationWeight m B D ≤ 1 := by
  calc
    _ ≤ ∑' n : ℕ, generationWeight n B D := le_tsum (fun n => generationWeight n B D) m
    _ = ENNReal.ofReal (Real.exp (-D)) := sum_generation_weights hB
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD))

private lemma lintegral_sum_generationWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B D : Ω → ℝ) (θ : Ω → ℝ≥0∞) (hb : Measurable B) (hd : Measurable D)
    (hθ : Measurable θ) (hb0 : ∀ ω, 0 ≤ B ω) :
    (∑' m : ℕ, ∫⁻ ω, generationWeight m (B ω) (D ω) * θ ω ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(D ω))) * θ ω ∂P := by
  have hm (m : ℕ) : Measurable (fun ω => generationWeight m (B ω) (D ω) * θ ω) :=
    (((Real.measurable_exp.comp (hb.add hd).neg).mul
      ((hb.pow_const m).div_const (m.factorial : ℝ))).ennreal_ofReal).mul hθ
  rw [← lintegral_tsum (fun m => (hm m).aemeasurable)]
  apply lintegral_congr
  intro ω
  rw [ENNReal.tsum_mul_right]
  exact congrArg (· * θ ω) (sum_generation_weights (D := D ω) (hb0 ω))

private noncomputable def aliveMass {g : ℕ} {Ω : Type*} (G : Genealogy g Ω) (t : ℝ≥0)
    (S : Set (State g)) (a : Cell) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if Alive G t ω a then Measure.dirac (position G t ω a) S else 0

private lemma intensity_eq_fold_addresses {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (t : ℝ≥0) (hm : MeasData G)
    (S : Set (State g)) (hS : MeasurableSet S) :
    reweightedIntensity P G t S = ∑' a : Cell, ((2 : ℝ≥0∞)⁻¹ ^ a.length) *
      ∫⁻ ω, aliveMass G t S a ω ∂P := by
  classical
  rw [intensity_eq_bind G P t hm,
    Measure.bind_apply hS (measurable_reweightedEmpirical G t hm).aemeasurable]
  let z := aliveMass G t S
  have hz (a : Cell) : Measurable (z a) :=
    ((Measure.measurable_coe hS).comp
      (Measure.measurable_dirac.comp (measurable_position (G := G) t a (hm a).1 (hm a).2.2.2))).ite
      (measurableSet_alive (G := G) t a (hm a).1 (hm a).2.1) measurable_const
  have hzg (a : Cell) : Measurable (fun ω => ((2 : ℝ≥0∞)⁻¹ ^ a.length) * z a ω) :=
    measurable_const.mul (hz a)
  have he (ω : Ω) : reweightedEmpirical G t ω S =
      ∑' a : Cell, ((2 : ℝ≥0∞)⁻¹ ^ a.length) * z a ω := by
    rw [reweightedEmpirical, Measure.sum_apply _ hS]
    apply tsum_congr
    intro a
    by_cases ha : Alive G t ω a <;> simp [z, aliveMass, ha, smul_apply, smul_eq_mul]
  simp_rw [he, lintegral_tsum (fun a => (hzg a).aemeasurable)]
  apply tsum_congr
  intro a
  exact lintegral_const_mul _ (hz a)

private lemma weighted_lineages_eq_killed {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (t : ℝ≥0) (hm : MeasData G)
    (S : Set (State g)) (hS : MeasurableSet S) (B D : Ω → ℝ) (θ : Ω → ℝ≥0∞)
    (hB : Measurable B) (hD : Measurable D) (hθ : Measurable θ) (hB0 : ∀ ω, 0 ≤ B ω)
    (hline : ∀ a : Cell,
      (∫⁻ ω, aliveMass G t S a ω ∂P) =
        ∫⁻ ω, generationWeight a.length (B ω) (D ω) * θ ω ∂P) :
    reweightedIntensity P G t S = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(D ω))) * θ ω ∂P := by
  classical
  rw [intensity_eq_fold_addresses P G t hm S hS]
  simp_rw [hline]
  rw [← tsum_fiberwise (g := fun a : Cell => a.length)]
  refine Eq.trans (tsum_congr fun m => ?_) (lintegral_sum_generationWeight P B D θ hB hD hθ hB0)
  have he (a : (fun a : Cell => a.length) ⁻¹' {m}) : a.1.length = m := a.2
  calc
    _ = ∑' a : (fun a : Cell => a.length) ⁻¹' {m}, ((2 : ℝ≥0∞)⁻¹ ^ a.1.length) *
        ∫⁻ ω, generationWeight m (B ω) (D ω) * θ ω ∂P := by
      apply tsum_congr
      intro a
      rw [he a]
    _ = _ := generation_mass_tsum m _

private noncomputable def killedPushforward {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (Y : Ω → X) (D : Ω → ℝ) : Measure X :=
  (P.withDensity (fun ω => ENNReal.ofReal (Real.exp (-(D ω))))).map Y

private lemma killedPushforward_apply {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (Y : Ω → X) (hY : Measurable Y) (D : Ω → ℝ)
    (S : Set X) (hS : MeasurableSet S) :
    killedPushforward P Y D S = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(D ω))) *
      S.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω) ∂P := by
  rw [killedPushforward, Measure.map_apply hY hS, withDensity_apply _ (hY hS),
    ← lintegral_indicator (hY hS)]
  apply lintegral_congr
  intro ω
  by_cases h : Y ω ∈ S <;> simp [h]

private lemma reweighted_eq_killedPushforward {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Genealogy g Ω) (t : ℝ≥0) (hm : MeasData G)
    (Y : Ω → State g) (hY : Measurable Y) (B D : Ω → ℝ) (hB : Measurable B) (hD : Measurable D)
    (hB0 : ∀ ω, 0 ≤ B ω)
    (hline : ∀ (a : Cell) (S : Set (State g)), MeasurableSet S →
      (∫⁻ ω, aliveMass G t S a ω ∂P) = ∫⁻ ω, generationWeight a.length (B ω) (D ω) *
        S.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω) ∂P) :
    reweightedIntensity P G t = killedPushforward P Y D := by
  ext S hS
  rw [killedPushforward_apply P Y hY D S hS]
  have hθ : Measurable (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω)) :=
    (measurable_const.indicator hS).comp hY
  exact weighted_lineages_eq_killed P G t hm S hS B D _ hB hD hθ hB0 (fun a => hline a S hS)

private lemma killedPushforward_zero {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (Y : Ω → X) (D : Ω → ℝ) (h : ∀ ω, D ω = 0) :
    killedPushforward P Y D = P.map Y := by
  have he : (fun ω => ENNReal.ofReal (Real.exp (-(D ω)))) = (1 : Ω → ℝ≥0∞) := by
    funext ω
    simp [h ω]
  rw [killedPushforward, he, withDensity_one]

private lemma lintegral_birth_depth {X : Type*} [MeasurableSpace X] (birthLaw : Cell → Measure X)
    (moment : ℕ → X → ℝ≥0∞)
    (step : ∀ (a : Cell) (c : Bool) (m : ℕ),
      (∫⁻ q, moment m q ∂birthLaw (c :: a)) = ∫⁻ q, moment (m + 1) q ∂birthLaw a) :
    ∀ (a : Cell) (m : ℕ),
      (∫⁻ q, moment m q ∂birthLaw a) = ∫⁻ q, moment (m + a.length) q ∂birthLaw [] := by
  intro a
  induction a with
  | nil => intro m; simp
  | cons c a ih =>
    intro m
    rw [step a c m, ih (m + 1), List.length_cons]
    rw [show m + 1 + a.length = m + (a.length + 1) by omega]

private lemma address_observation_from_birth_laws {X : Type*} [MeasurableSpace X]
    (birthLaw : Cell → Measure X) (moment : ℕ → X → ℝ≥0∞) (observation : Cell → ℝ≥0∞)
    (survive : ∀ a, observation a = ∫⁻ q, moment 0 q ∂birthLaw a)
    (divide : ∀ (a : Cell) (c : Bool) (m : ℕ),
      (∫⁻ q, moment m q ∂birthLaw (c :: a)) = ∫⁻ q, moment (m + 1) q ∂birthLaw a) :
    ∀ a, observation a = ∫⁻ q, moment a.length q ∂birthLaw [] := by
  intro a
  rw [survive a, lintegral_birth_depth birthLaw moment divide a 0, zero_add]

end SummingGenerations

section ConditionalLineageBridge

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def Φ {F : ℝ≥0 → State g → State g}
    (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ s, LipschitzWith K (F s))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (τ : ℝ) (ν : Measure (Noise g)) (b d : Rate g) (T : ℝ≥0)
    (f : State g → ℝ≥0∞) (m : ℕ) (q : Shape g) : ℝ≥0∞ :=
  generationMoment hF K hK h0 τ ν b d f m q.1 (T - q.1) q.2

private lemma Φ_measurable {F : ℝ≥0 → State g → State g}
    (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ s, LipschitzWith K (F s))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (τ : ℝ) (ν : Measure (Noise g)) [SFinite ν] {b d : Rate g}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d)) (T : ℝ≥0)
    {f : State g → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measurable (Φ hF K hK h0 τ ν b d T f m) := by
  have hp : Measurable (fun q : Shape g => (q.1, T - q.1, q.2)) :=
    measurable_fst.prodMk ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hm := measurable_generationMoment hF K hK h0 τ ν (b := b) (d := d) (f := f) hb hd hf m
  have h := hm.comp hp
  unfold Φ
  exact h

private lemma integrated_rate_add {b d : Rate g}
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {C : ℝ} (hb0 : ∀ a y, 0 ≤ b a y) (hd0 : ∀ a y, 0 ≤ d a y)
    (hbd : ∀ a y, b a y + d a y ≤ C) (s T : ℝ≥0) (x : C(ℝ≥0, State g)) :
    integrated_rate (b + d) s T x = integrated_rate b s T x + integrated_rate d s T x := by
  have hB : Measurable (rateAlong b s x) := (measurable_rateAlong hb).comp
    ((measurable_const (a := (s,x))).prodMk measurable_id)
  have hD : Measurable (rateAlong d s x) := (measurable_rateAlong hd).comp
    ((measurable_const (a := (s,x))).prodMk measurable_id)
  exact intervalIntegral.integral_add
    (intervalIntegrable_of_measurable_bounded_nonneg hB
      (fun r => hb0 (s + r.toNNReal) (x r.toNNReal))
      (fun r => (le_add_of_nonneg_right (hd0 _ _)).trans (hbd _ _)) 0 T)
    (intervalIntegrable_of_measurable_bounded_nonneg hD
      (fun r => hd0 (s + r.toNNReal) (x r.toNNReal))
      (fun r => (le_add_of_nonneg_left (hb0 _ _)).trans (hbd _ _)) 0 T)

set_option maxHeartbeats 600000 in
-- Elaborating the birth-law and renewal rewrites together requires more heartbeats.
private lemma lineage_bridge {F : ℝ≥0 → State g → State g}
    (hF : Measurable (Function.uncurry F)) (K : ℝ≥0)
    (hK : ∀ s, LipschitzWith K (F s))
    (h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T)
    (τ : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Genealogy g Ω) (hm : MeasData G) {D : Drivers g Ω} {μ₀ : Measure (State g)}
    (hI : HasLaw D.initial μ₀ P) (hind : iIndepFun (driverFamily D) P)
    (hB : ∀ a k, IsBrownianReal (fun t ω => D.brownian a t ω k) P)
    (hE : ∀ a, HasLaw (D.clock a) (expMeasure 1) P)
    (hM : ∀ a, HasLaw (D.mark a) (volume.restrict (Icc (0 : ℝ) 1)) P)
    (hroot : ∀ᵐ ω ∂P, G.birth [] ω = 0 ∧ G.path [] ω 0 = D.initial ω)
    {b d : Rate g} (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    {C : ℝ} (hb0 : ∀ t x, 0 ≤ b t x) (hd0 : ∀ t x, 0 ≤ d t x) (hbd : ∀ t x, b t x + d t x ≤ C)
    (T : ℝ≥0)
    (hContinuous : ∀ᵐ ω ∂P, Continuous (G.path [] ω))
    (hX : ∀ᵐ ω ∂P, ∀ u ≤ T, stagePath hF K hK h0 τ 0 T
      (D.initial ω, fun k => scalarDriver D [] k ω) u = G.path [] ω u)
    (hSurvive : ∀ (S : Set (State g)), MeasurableSet S → ∀ (a : Cell),
      (∫⁻ ω, aliveMass G T S a ω ∂P) = ∫⁻ q, Φ hF K hK h0 τ
        (P.map fun ω k => scalarDriver D [] k ω) b d T (S.indicator (fun _ => 1)) 0 q
          ∂birthLaw P G T a)
    (hDivide : ∀ (S : Set (State g)), MeasurableSet S → ∀ (a : Cell) (c : Bool) (m : ℕ),
      let w (ω : Ω) (k : Fin g) := scalarDriver D [] k ω
      let ν := P.map w
      let f := S.indicator (fun _ => (1 : ℝ≥0∞))
      (∫⁻ q, Φ hF K hK h0 τ ν b d T f m q ∂birthLaw P G T (c :: a)) =
        ∫⁻ q, ∫⁻ B, renewalPayoff hF K hK h0 τ ν b d f m q.1 (T - q.1)
          (stagePath hF K hK h0 τ q.1 (T - q.1) (q.2,B)) ∂ν ∂birthLaw P G T a) :
    let X (ω : Ω) := liftPath (G.path [] ω)
    reweightedIntensity P G T = killedPushforward P (fun ω => G.path [] ω T)
      (fun ω => integrated_rate d 0 T (X ω)) := by
  let w (ω : Ω) (k : Fin g) := scalarDriver D [] k ω
  let ν := P.map w
  let X (ω : Ω) := liftPath (G.path [] ω)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (scalarArray_AEMeasurable (hB []))).mpr inferInstance
  have hcoord (t : ℝ≥0) : Measurable (fun ω => G.path [] ω t) :=
    (hm []).2.2.2.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hXm : Measurable X := measurable_liftPath.comp (measurable_pi_iff.2 hcoord)
  let Ib (ω : Ω) := integrated_rate b 0 T (X ω)
  let Id (ω : Ω) := integrated_rate d 0 T (X ω)
  have hIb : Measurable Ib := (measurable_integratedRate hb).comp
    (measurable_const.prodMk (measurable_const.prodMk hXm))
  have hId : Measurable Id := (measurable_integratedRate hd).comp
    (measurable_const.prodMk (measurable_const.prodMk hXm))
  let Y (ω : Ω) := G.path [] ω T
  refine reweighted_eq_killedPushforward P G T hm Y (hcoord T) Ib Id hIb hId
    (fun ω => intervalIntegral.integral_nonneg T.2
      (fun r _ => hb0 (0 + r.toNNReal) ((X ω) r.toNNReal))) ?_
  intro a S hS
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  let mval := Φ hF K hK h0 τ ν b d T f
  have hstep (a : Cell) (c : Bool) (m : ℕ) :
      (∫⁻ q, mval m q ∂birthLaw P G T (c :: a)) = ∫⁻ q, mval (m + 1) q ∂birthLaw P G T a := by
    rw [hDivide S hS a c m]
    apply lintegral_congr
    intro q
    exact (generationMoment_renewal_eq hF K hK h0 τ P hI hind hB hE hM [] hb hd
      hb0 hd0 hbd hf q.1 (T - q.1) q.2 m).symm
  have hobs := address_observation_from_birth_laws (birthLaw P G T) mval
    (fun a => ∫⁻ ω, aliveMass G T S a ω ∂P) (hSurvive S hS) hstep a
  have hmval : Measurable (mval a.length) := Φ_measurable hF K hK h0 τ ν hb hd T hf a.length
  have hj : Measurable (fun y : State g => ((0 : ℝ≥0), y)) :=
    measurable_const.prodMk measurable_id
  rw [hobs, root_birthLaw_eq T hI hroot, lintegral_map hmval hj]
  have he (y : State g) : mval a.length (0,y) = generationMoment hF K hK h0 τ ν
      b d f a.length 0 T y := by simp only [mval, Φ, tsub_zero]
  simp_rw [he]
  rw [generationMoment_initial_average hF K hK h0 P hI hind hB hE hM [] τ hb hd hf 0 T a.length]
  apply lintegral_congr_ae
  filter_upwards [hX, hContinuous] with ω hω hcω
  have hc (u : ℝ≥0) : X ω u = G.path [] ω u := by
    rw [show X ω = ⟨G.path [] ω,hcω⟩ from liftPath_of_continuous _ hcω]
    rfl
  rw [generationPayoff_eq_of_prefix b d f a.length 0 T (fun u hu => (hω u hu).trans (hc u).symm)]
  rw [generationPayoff, integrated_rate_add hb hd hb0 hd0 hbd 0 T (X ω), hc T]
  rfl

end ConditionalLineageBridge

section ApplyingLineageLaws

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μ₀ : Measure (State g)} {Ψ : ℝ≥0 → State g → ℝ} {D : Drivers g Ω} {G : Genealogy g Ω}
  (M : LineageData g) (hF : ∀ t x, M.F t x = -gradient (Ψ t) x)
  (h : IsBranchingSDE P μ₀ Ψ M.b M.d M.τ D G)

private noncomputable def founderNoise (P : Measure Ω) (D : Drivers g Ω) : Measure (Noise g) :=
  P.map (fun ω i => scalarDriver D [] i ω)

include h

private lemma lintegral_drivingLaw {f : Driving g → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, f ξ ∂drivingLaw P D) = ∫⁻ ω, f (packDrivers D ω) ∂P :=
  lintegral_map' hf.aemeasurable (aemeasurable_packDrivers h)

private lemma map_coords_eq_founderNoise (a : Cell) :
    (drivingLaw P D).map (fun ξ i => drivingCoord a i ξ) = founderNoise P D := by
  have hm : Measurable (fun (ξ : Driving g) (i : Fin g) => drivingCoord a i ξ) :=
    measurable_pi_iff.2 (measurable_drivingCoord a)
  rw [map_drivingLaw h hm]
  simp only [Function.comp_def, drivingCoord_packDrivers]
  change P.map (fun ω i => scalarDriver D a i ω) = P.map (fun ω i => scalarDriver D [] i ω)
  have ha : iIndepFun (scalarDriver D a) P := iIndepFun_scalarDriver h.2.2.2.2.1 a
  have hroot : iIndepFun (scalarDriver D []) P := iIndepFun_scalarDriver h.2.2.2.2.1 []
  have hma (i : Fin g) : AEMeasurable (scalarDriver D a i) P :=
    aemeasurable_lift_real (h.2.1 a i).aemeasurable
  have hmroot (i : Fin g) : AEMeasurable (scalarDriver D [] i) P :=
    aemeasurable_lift_real (h.2.1 [] i).aemeasurable
  rw [ha.map_fun_eq_pi_map hma, hroot.map_fun_eq_pi_map hmroot]
  congr 1
  funext i
  exact brownian_path_map_eq (h.2.1 a i) (h.2.1 [] i)

include hF in
private lemma lintegral_birthLaw_driving (T : ℝ≥0) (a : Cell)
    {f : Shape g → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q, f q ∂birthLaw P G T a) = ∫⁻ ξ,
      (if M.birth a ξ ≤ T then f ((M.birth a ξ).toNNReal, M.start a ξ) else 0)
        ∂drivingLaw P D := by
  classical
  have hm : MeasData G := h.2.2.2.2.2.1
  let A (ξ : Driving g) :=
    if M.birth a ξ ≤ T then f ((M.birth a ξ).toNNReal, M.start a ξ) else 0
  have hA : Measurable A := (hf.comp ((M.measurable_birth a).ennreal_toNNReal.prodMk
    (M.measurable_start a))).ite (measurableSet_le (M.measurable_birth a) measurable_const)
      measurable_const
  change _ = ∫⁻ ξ, A ξ ∂drivingLaw P D
  rw [lintegral_birthLaw P G T a (hm a).1 (hm a).2.2.2 hf, lintegral_drivingLaw M h hA]
  apply lintegral_congr_ae
  filter_upwards [ae_lineage M hF h] with ω hω
  obtain ⟨he, hx⟩ := hω a
  by_cases hb : G.birth a ω ≤ (T : ℝ≥0∞)
  · have hborn := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    rw [indicator_of_mem hb]
    simp only [A, birthState, ← he, hb, ite_true, (hx hborn).1]
  · rw [indicator_of_notMem hb]
    simp only [A, ← he, hb, ite_false]

omit h in
private lemma lineage_age_coe {β : ℝ≥0∞} {T : ℝ≥0} (hβ : β ≤ (T : ℝ≥0∞)) :
    ((T - β.toNNReal : ℝ≥0) : ℝ) = (T : ℝ) - β.toReal := by
  have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hβ
  lift β to ℝ≥0 using hfin
  change ((T - β : ℝ≥0) : ℝ) = (T : ℝ) - (β : ℝ)
  exact NNReal.coe_sub (ENNReal.coe_le_coe.mp hβ)

omit h in
private lemma stagePath_lineage (a : Cell) (ξ : Driving g) (T : ℝ≥0) :
    ∀ u ≤ T, stagePath M.hF M.K M.hK M.h0 M.τ (M.birth a ξ).toNNReal T
      (M.start a ξ, fun i => drivingCoord a i ξ) u = M.path a ξ u := by
  let ν : Noise g := fun i => drivingCoord a i ξ
  have hn : vectorize ν = drivingNoise a ξ := rfl
  have he : stagePath M.hF M.K M.hK M.h0 M.τ (M.birth a ξ).toNNReal T (M.start a ξ, ν) =
      truncatePath T (M.path a ξ) := by
    apply stagePath_eqOn
    intro u _
    have hx : M.path a ξ = additiveNoiseSolution M.hF M.K M.hK M.h0
        (M.birth a ξ).toNNReal (M.start a ξ) (Real.sqrt M.τ • drivingNoise a ξ) := rfl
    have hh := additiveNoiseSolution_eq M.hF M.K M.hK M.h0 (M.birth a ξ).toNNReal
      (M.start a ξ) (Real.sqrt M.τ • drivingNoise a ξ) u
    simpa only [← hx, forcedPath, ContinuousMap.coe_mk, ContinuousMap.smul_apply, ← smul_sub, hn]
      using hh
  intro u hu
  rw [he, truncatePath_apply, min_eq_left hu]

variable [IsProbabilityMeasure P]

include hF in
private lemma lintegral_birth_and_noise (T : ℝ≥0) (a : Cell)
    {f : Shape g × Noise g → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, (if M.birth a ξ ≤ T then f (((M.birth a ξ).toNNReal, M.start a ξ),
      fun i => drivingCoord a i ξ) else 0) ∂drivingLaw P D) =
      ∫⁻ q, ∫⁻ w, f (q, w) ∂founderNoise P D ∂birthLaw P G T a := by
  classical
  let μ := drivingLaw P D
  let U := M.lineageState a
  let V (ξ : Driving g) (i : Fin g) := drivingCoord a i ξ
  let K (p : BirthState g × Noise g) :=
    if p.1.1 ≤ T then f ((p.1.1.toNNReal, p.1.2), p.2) else 0
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_drivingLaw h
  have hν : IsProbabilityMeasure (founderNoise P D) :=
    (Measure.isProbabilityMeasure_map_iff (scalarArray_AEMeasurable (h.2.1 []))).mpr inferInstance
  have hU : Measurable U := M.measurable_lineageState a
  have hV : Measurable V := measurable_pi_iff.2 (measurable_drivingCoord a)
  have hK : Measurable K := (hf.comp
    ((measurable_fst.fst.ennreal_toNNReal.prodMk measurable_fst.snd).prodMk measurable_snd)).ite
    (measurableSet_le measurable_fst.fst measurable_const) measurable_const
  have hind : IndepFun U V μ := M.indepFun_state_coords (iIndepFun_drivingLaw h) a
  change (∫⁻ ξ, K (U ξ, V ξ) ∂μ) = _
  rw [lintegral_comp_of_indepFun hU.aemeasurable hV.aemeasurable hind hK,
    show μ.map V = founderNoise P D from map_coords_eq_founderNoise M h a]
  rw [lintegral_birthLaw_driving M hF h T a hf.lintegral_prod_right']
  apply lintegral_congr
  intro ξ
  change (∫⁻ w, (if M.birth a ξ ≤ T then
      f (((M.birth a ξ).toNNReal, M.start a ξ), w) else 0) ∂founderNoise P D) = _
  by_cases hb : M.birth a ξ ≤ (T : ℝ≥0∞) <;> simp [hb]

open scoped Classical in
omit [IsProbabilityMeasure P] in
include hF in
private lemma lintegral_alive_driving (T : ℝ≥0) (a : Cell) (S : Set (State g))
    (hS : MeasurableSet S) :
    (∫⁻ ω, aliveMass G T S a ω ∂P) = ∫⁻ ξ,
      (if M.alive a T ξ then S.indicator (fun _ => (1 : ℝ≥0∞)) (M.pos a T ξ) else 0)
        ∂drivingLaw P D := by
  classical
  let J (ξ : Driving g) :=
    if M.alive a T ξ then S.indicator (fun _ => (1 : ℝ≥0∞)) (M.pos a T ξ) else 0
  have hage : Measurable (fun ξ => ((T : ℝ) - (M.birth a ξ).toReal).toNNReal) :=
    measurable_real_toNNReal.comp (measurable_const.sub (M.measurable_birth a).ennreal_toReal)
  have hP : Measurable (M.pos a T) :=
    LineageData.measurable_path_eval.comp (hage.prodMk (M.measurable_path a))
  have hJ : Measurable J := ((measurable_const.indicator hS).comp hP).ite
    ((measurableSet_le (M.measurable_birth a) measurable_const).inter
      (measurableSet_lt measurable_const ((M.measurable_birth a).add (M.measurable_life a))))
    measurable_const
  change _ = ∫⁻ ξ, J ξ ∂drivingLaw P D
  rw [lintegral_drivingLaw M h hJ]
  apply lintegral_congr_ae
  filter_upwards [ae_lineage M hF h] with ω hω
  let ξ := packDrivers D ω
  obtain ⟨he, hX⟩ := hω a
  have hbEq : G.birth a ω = M.birth a ξ := he
  change aliveMass G T S a ω = J ξ
  dsimp only [J]
  by_cases hb : G.birth a ω ≤ (T : ℝ≥0∞)
  · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
    obtain ⟨_, hp, hl, _⟩ := hX hfin
    have hAlive : Alive G T ω a ↔ M.alive a T ξ := by
      change (G.birth a ω ≤ T ∧ (T : ℝ≥0∞) < G.birth a ω + G.lifetime a ω) ↔
        (M.birth a ξ ≤ T ∧ (T : ℝ≥0∞) < M.birth a ξ + M.life a ξ)
      rw [← hbEq, ← hl]
    have hPos : position G T ω a = M.pos a T ξ := by
      unfold position LineageData.pos
      rw [← hbEq]
      exact hp _
    by_cases ha : Alive G T ω a
    · rw [aliveMass, ite_eq_left ha, hPos]
      simp only [hAlive.mp ha, ite_true, Measure.dirac_apply' _ hS, indicator_apply, Pi.one_apply]
    · rw [aliveMass, ite_eq_right ha, ite_eq_right (hAlive.not.mp ha)]
  · have hr : ¬ Alive G T ω a := fun hn => hb hn.1
    have hs : ¬ M.alive a T ξ := fun hn => hb (hbEq.symm ▸ hn.1)
    rw [aliveMass, ite_eq_right hr, ite_eq_right hs]

attribute [local irreducible] stagePath generationPayoff

set_option maxHeartbeats 800000 in
-- Instantiating the measured kernels and identifying both survival integrands costs heartbeats.
include hF in
private lemma survival_moment (T : ℝ≥0) (S : Set (State g)) (hS : MeasurableSet S) (a : Cell) :
    (∫⁻ ω, aliveMass G T S a ω ∂P) = ∫⁻ q, Φ M.hF M.K M.hK M.h0 M.τ (founderNoise P D)
      M.b M.d T (S.indicator (fun _ => 1)) 0 q ∂birthLaw P G T a := by
  classical
  let μ := drivingLaw P D
  let f : State g → ℝ≥0∞ := S.indicator (fun _ => 1)
  let fobs (q : ℝ≥0∞ × C(ℝ≥0, State g)) := f (q.2 ((T : ℝ) - q.1.toReal).toNNReal)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_drivingLaw h
  have hf : Measurable f := measurable_const.indicator hS
  have ho : Measurable fobs := hf.comp (LineageData.measurable_path_eval.comp
    ((measurable_real_toNNReal.comp (measurable_const.sub measurable_fst.ennreal_toReal)).prodMk
      measurable_snd))
  let Arg (p : Shape g × Noise g) : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) :=
    (p.1.1, T - p.1.1, stagePath M.hF M.K M.hK M.h0 M.τ p.1.1 (T - p.1.1) (p.1.2, p.2))
  let F := (fun p : ℝ≥0 × ℝ≥0 × C(ℝ≥0, State g) =>
    generationPayoff M.b M.d f 0 p.1 p.2.1 p.2.2) ∘ Arg
  have hT : Measurable (fun p : Shape g × Noise g => T - p.1.1) :=
    measurable_const.sub measurable_fst.fst
  have hPath : Measurable (fun p : Shape g × Noise g =>
      stagePath M.hF M.K M.hK M.h0 M.τ p.1.1 (T - p.1.1) (p.1.2, p.2)) :=
    (measurable_stagePath M.hF M.K M.hK M.h0 M.τ).comp
      (measurable_fst.fst.prodMk (hT.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hArg : Measurable Arg := measurable_fst.fst.prodMk (hT.prodMk hPath)
  have hPay : Measurable F :=
    (measurable_generationPayoff (b := M.b) (d := M.d) (f := f) M.hb M.hd hf 0).comp hArg
  rw [lintegral_alive_driving M hF h T a S hS]
  change (∫⁻ ξ, (if M.alive a T ξ then fobs (M.birth a ξ, M.path a ξ) else 0) ∂μ) = _
  rw [M.lintegral_alive (iIndepFun_drivingLaw h) a (hasLaw_drivingClock h a) ho T]
  calc
    _ = ∫⁻ ξ, (if M.birth a ξ ≤ T then F (((M.birth a ξ).toNNReal, M.start a ξ),
          fun i => drivingCoord a i ξ) else 0) ∂μ := by
      apply lintegral_congr
      intro ξ
      by_cases hb : M.birth a ξ ≤ (T : ℝ≥0∞)
      · rw [ite_eq_left hb, ite_eq_left hb]
        let A := T - (M.birth a ξ).toNNReal
        have hA : (A : ℝ) = (T : ℝ) - (M.birth a ξ).toReal := lineage_age_coe hb
        change _ = generationPayoff M.b M.d f 0 (M.birth a ξ).toNNReal A
          (stagePath M.hF M.K M.hK M.h0 M.τ (M.birth a ξ).toNNReal A
            (M.start a ξ, fun i => drivingCoord a i ξ))
        rw [generationPayoff_eq_of_prefix M.b M.d f 0 _ A (stagePath_lineage M a ξ A)]
        simp only [generationPayoff, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          fobs, ← hA, Real.toNNReal_coe]
        rfl
      · rw [ite_eq_right hb, ite_eq_right hb]
    _ = ∫⁻ q, ∫⁻ w, F (q, w) ∂founderNoise P D ∂birthLaw P G T a :=
      lintegral_birth_and_noise M hF h T a hPay
    _ = _ := rfl

include hF in
private lemma daughter_moment (T : ℝ≥0) {f : State g → ℝ≥0∞} (hf : Measurable f)
    (a : Cell) (c : Bool) (m : ℕ) :
    (∫⁻ q, Φ M.hF M.K M.hK M.h0 M.τ (founderNoise P D) M.b M.d T f m q
      ∂birthLaw P G T (c :: a)) =
      ∫⁻ q, ∫⁻ w, renewalPayoff M.hF M.K M.hK M.h0 M.τ (founderNoise P D) M.b M.d f m
        q.1 (T - q.1) (stagePath M.hF M.K M.hK M.h0 M.τ q.1 (T - q.1) (q.2,w))
          ∂founderNoise P D ∂birthLaw P G T a := by
  classical
  let μ := drivingLaw P D
  let ν := founderNoise P D
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_drivingLaw h
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (scalarArray_AEMeasurable (h.2.1 []))).mpr inferInstance
  let V := Φ M.hF M.K M.hK M.h0 M.τ ν M.b M.d T f m
  let F (p : Shape g × Noise g) := renewalPayoff M.hF M.K M.hK M.h0 M.τ ν M.b M.d f m
    p.1.1 (T - p.1.1) (stagePath M.hF M.K M.hK M.h0 M.τ p.1.1 (T - p.1.1) (p.1.2,p.2))
  have hV : Measurable V := Φ_measurable M.hF M.K M.hK M.h0 M.τ ν M.hb M.hd T hf m
  have hT : Measurable (fun p : Shape g × Noise g => T - p.1.1) :=
    measurable_const.sub measurable_fst.fst
  have hPath : Measurable (fun p : Shape g × Noise g =>
      stagePath M.hF M.K M.hK M.h0 M.τ p.1.1 (T - p.1.1) (p.1.2,p.2)) :=
    (measurable_stagePath M.hF M.K M.hK M.h0 M.τ).comp
      (measurable_fst.fst.prodMk (hT.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hPay : Measurable F :=
    (measurable_renewalPayoff M.hF M.K M.hK M.h0 M.τ ν M.hb M.hd hf m).comp
      (measurable_fst.fst.prodMk (hT.prodMk hPath))
  change (∫⁻ q, V q ∂birthLaw P G T (c :: a)) = ∫⁻ q, ∫⁻ w, F (q,w) ∂ν ∂birthLaw P G T a
  rw [lintegral_birthLaw_driving M hF h T (c :: a) hV,
    M.lintegral_daughter_birth (iIndepFun_drivingLaw h) c a (hasLaw_drivingClock h a)
      (hasLaw_drivingMark h a) hV T, ← lintegral_birth_and_noise M hF h T a hPay]
  apply lintegral_congr
  intro ξ
  by_cases hb : M.birth a ξ ≤ (T : ℝ≥0∞)
  · rw [ite_eq_left hb, ite_eq_left hb]
    let s := (M.birth a ξ).toNNReal
    let A := T - s
    let X := stagePath M.hF M.K M.hK M.h0 M.τ s A (M.start a ξ, fun i => drivingCoord a i ξ)
    have hX (r : ℝ≥0) (hr : r ≤ A) : X r = M.path a ξ r := stagePath_lineage M a ξ A r hr
    have hA : (A : ℝ) = (T : ℝ) - (M.birth a ξ).toReal := lineage_age_coe hb
    change _ = renewalPayoff M.hF M.K M.hK M.h0 M.τ ν M.b M.d f m s A X
    rw [renewalPayoff, ← hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    have hu : r.toNNReal ≤ A := by
      have hru : (r.toNNReal : ℝ) ≤ (A : ℝ) := (Real.coe_toNNReal _ hr.1.le).trans_le hr.2
      exact_mod_cast hru
    rw [divisionPrefactor_eq_of_prefix M.b M.d s r.toNNReal (fun v hv => hX v (hv.trans hu)),
      hX _ hu]
    simp only [V, Φ, divisionPrefactor, integrated_rate, LineageData.hazard, s,
      integratedIntensity, LineageData.lineageRate, rateAlong, Pi.add_apply,
      Real.coe_toNNReal _ hr.1.le, A, tsub_add_eq_tsub_tsub]
  · rw [ite_eq_right hb, ite_eq_right hb]

include hF in
private lemma reweightedIntensity_killed (T : ℝ≥0) :
    reweightedIntensity P G T = killedPushforward P (fun ω => G.path [] ω T)
      (fun ω => integrated_rate M.d 0 T (liftPath (G.path [] ω))) := by
  have hraw := h.2.2.2.2.2.2
  have hroot : ∀ᵐ ω ∂P, G.birth [] ω = 0 ∧ G.path [] ω 0 = D.initial ω :=
    hraw.mono fun _ hω => ⟨hω.1, hω.2.1⟩
  have hcont : ∀ᵐ ω ∂P, Continuous (G.path [] ω) := by
    filter_upwards [hraw] with ω hω
    exact (hω.2.2.2.2 [] (by simp [hω.1])).1
  have hX : ∀ᵐ ω ∂P, ∀ u ≤ T, stagePath M.hF M.K M.hK M.h0 M.τ 0 T
      (D.initial ω, fun i => scalarDriver D [] i ω) u = G.path [] ω u := by
    filter_upwards [ae_lineage M hF h, hroot] with ω hω hr
    intro u hu
    have ha := (hω []).2 (by simp [hr.1])
    rw [ha.2.1 u]
    simpa only [LineageData.birth_nil, ENNReal.toNNReal_zero, LineageData.start_nil,
      drivingInitial_packDrivers, drivingCoord_packDrivers, scalarDriver] using
      stagePath_lineage M [] (packDrivers D ω) T u hu
  exact lineage_bridge M.hF M.K M.hK M.h0 M.τ P G h.2.2.2.2.2.1 h.1 h.2.2.2.2.1
    h.2.1 h.2.2.1 h.2.2.2.1 hroot M.hb M.hd (fun t x => (M.hrates t x).1)
    (fun t x => (M.hrates t x).2) M.hC T hcont hX (survival_moment M hF h T)
    (fun S hS a c m => daughter_moment M hF h T (measurable_const.indicator hS) a c m)

end ApplyingLineageLaws

section KilledFounderLaw

variable {g : ℕ}

private noncomputable def founderWeight (M : LineageData g) (t : ℝ≥0) (ξ : Driving g) : ℝ≥0∞ :=
  ENNReal.ofReal (killingSurvival M.d 0 (M.path [] ξ) t)

private lemma measurable_founderWeight (M : LineageData g) (t : ℝ≥0) :
    Measurable (founderWeight M t) :=
  ((measurable_killingSurvival M.hd).comp ((measurable_const (a := (0 : ℝ≥0))).prodMk
    ((measurable_const (a := t)).prodMk (M.measurable_path [])))).ennreal_ofReal

private lemma measurable_founderPosition (M : LineageData g) (t : ℝ≥0) :
    Measurable (fun ξ => M.path [] ξ t) :=
  (ContinuousMap.measurable_eval t).comp (M.measurable_path [])

private noncomputable def canonicalKilledLaw (μ : Measure (Driving g))
    (M : LineageData g) (t : ℝ≥0) : Measure (State g) :=
  (μ.withDensity (founderWeight M t)).map (fun ξ => M.path [] ξ t)

private lemma canonicalKilledLaw_mass (μ : Measure (Driving g)) (M : LineageData g) (t : ℝ≥0) :
    canonicalKilledLaw μ M t univ ≤ μ univ := by
  rw [canonicalKilledLaw, Measure.map_apply (measurable_founderPosition M t) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : Driving g, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ξ
      rw [founderWeight, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (killingSurvival_le_one (fun u x => (M.hrates u x).2)
        0 (M.path [] ξ) (show (0 : ℝ) ≤ (t : ℝ) from t.2))
    _ = _ := by simp

private lemma integral_canonicalKilledLaw (μ : Measure (Driving g)) (M : LineageData g)
    (t : ℝ≥0) {f : State g → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂canonicalKilledLaw μ M t) =
      ∫ ξ, killingSurvival M.d 0 (M.path [] ξ) t * f (M.path [] ξ t) ∂μ := by
  rw [canonicalKilledLaw, integral_map (measurable_founderPosition M t).aemeasurable
    hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_founderWeight M t)
      (ae_of_all _ fun ξ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change (ENNReal.ofReal (killingSurvival M.d 0 (M.path [] ξ) t)).toReal • f (M.path [] ξ t) = _
    rw [ENNReal.toReal_ofReal (killingSurvival_nonneg M.d 0 _ _), smul_eq_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ₀ : Measure (State g)} {Ψ : ℝ≥0 → State g → ℝ} {D : Drivers g Ω} {G : Genealogy g Ω}
  (M : LineageData g) (hF : ∀ t x, M.F t x = -gradient (Ψ t) x)
  (h : IsBranchingSDE P μ₀ Ψ M.b M.d M.τ D G)

include hF h in
private lemma reweighted_eq_canonicalKilledLaw (t : ℝ≥0) :
    reweightedIntensity P G t = canonicalKilledLaw (drivingLaw P D) M t := by
  let Y (ξ : Driving g) := M.path [] ξ t
  have hy : Measurable (fun ω => G.path [] ω t) :=
    (h.2.2.2.2.2.1 []).2.2.2.comp ((measurable_const (a := t)).prodMk measurable_id)
  have hY : Measurable Y := measurable_founderPosition M t
  have he : canonicalKilledLaw (drivingLaw P D) M t =
      killedPushforward (drivingLaw P D) Y (fun ξ => integrated_rate M.d 0 t (M.path [] ξ)) := rfl
  rw [reweightedIntensity_killed M hF h t, he]
  ext S hS
  rw [killedPushforward_apply P _ hy _ S hS,
    killedPushforward_apply (drivingLaw P D) Y hY _ S hS]
  let f (ξ : Driving g) := founderWeight M t ξ * S.indicator (fun _ => (1 : ℝ≥0∞)) (Y ξ)
  have hf : Measurable f := (measurable_founderWeight M t).mul
    ((measurable_const.indicator hS).comp hY)
  change _ = ∫⁻ ξ, f ξ ∂drivingLaw P D
  rw [lintegral_drivingLaw M h hf]
  apply lintegral_congr_ae
  filter_upwards [ae_lineage M hF h, h.2.2.2.2.2.2] with ω hω hraw
  let ξ := packDrivers D ω
  have hp (u : ℝ≥0) : G.path [] ω u = M.path [] ξ u :=
    ((hω []).2 (by simp [hraw.1])).2.1 u
  have hLift : liftPath (G.path [] ω) = M.path [] ξ := by
    rw [funext hp, liftPath_of_continuous _ (M.path [] ξ).continuous]
    ext u
    rfl
  rw [hLift, hp t]
  rfl

include hF in
private lemma generator_eq_diffusionOperator (t : ℝ≥0) (θ : State g → ℝ) (x : State g) :
    additiveNoiseGenerator M.F M.τ θ t x = diffusionOperator Ψ M.τ t θ x := by
  rw [additiveNoiseGenerator_eq_inner, hF t x, diffusionOperator, inner_neg_left]

include hF h in
private lemma reweightedRHS_eq_expected (θ : State g → ℝ) (hθ : ContDiff ℝ 2 θ) (r : ℝ) :
    reweightedRHS P G Ψ M.d M.τ θ r.toNNReal = ∫ ξ,
      killedGeneratorAlong M.F M.d M.τ θ 0 (M.path [] ξ) r ∂drivingLaw P D := by
  let u := r.toNNReal
  let f (x : State g) := diffusionOperator Ψ M.τ u θ x - M.d u x * θ x
  have ht : Measurable (fun x : State g => (u,x)) := measurable_const.prodMk measurable_id
  have hg := (measurable_additiveNoiseGenerator M.hF M.τ hθ).comp ht
  have hf : Measurable f := by
    have hh : Measurable (fun x : State g =>
      additiveNoiseGenerator M.F M.τ θ u x - M.d u x * θ x) :=
      hg.sub ((M.hd.comp ht).mul hθ.continuous.measurable)
    simpa only [f, generator_eq_diffusionOperator M hF] using hh
  change (∫ x, f x ∂reweightedIntensity P G u) = _
  rw [reweighted_eq_canonicalKilledLaw M hF h u, integral_canonicalKilledLaw _ M u hf]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    simp only [killedGeneratorAlong, zero_add, f, u, generator_eq_diffusionOperator M hF]

include h in
private lemma founderDynkin (hτ : 0 ≤ M.τ) (t : ℝ≥0) {θ : State g → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ) :
    IntervalIntegrable (fun r => ∫ ξ,
      killedGeneratorAlong M.F M.d M.τ θ 0 (M.path [] ξ) r ∂drivingLaw P D) volume 0 t ∧
    (∫ ξ, killingSurvival M.d 0 (M.path [] ξ) t * θ (M.path [] ξ t) ∂drivingLaw P D) =
      (∫ ξ, θ (drivingInitial ξ) ∂drivingLaw P D) + ∫ r in (0 : ℝ)..(t : ℝ), ∫ ξ,
        killedGeneratorAlong M.F M.d M.τ θ 0 (M.path [] ξ) r ∂drivingLaw P D := by
  let μ := drivingLaw P D
  let e := EuclideanSpace.basisFun (Fin g) ℝ
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_drivingLaw h
  have hind := iIndepFun_drivingLaw h
  have hxW : IndepFun (drivingInitial (g := g)) (drivingNoise []) μ := by
    have hi := (M.indepFun_state_coords hind []).comp measurable_snd measurable_vectorize
    exact hi
  have hcoord (i : Fin g) (ξ : Driving g) :
      brownianCoordinatePath e i (drivingNoise [] ξ) = drivingCoord [] i ξ := by
    ext u
    simp only [e, brownianCoordinatePath_apply, EuclideanSpace.basisFun_repr, drivingNoise_apply]
  have hc : iIndepFun (fun i ξ => brownianCoordinatePath e i (drivingNoise [] ξ)) μ := by
    simp_rw [hcoord]
    let j : Fin g → DriverIndex g := fun i => .inr ([], .inl i)
    have hj : Injective j := by
      intro i k he
      simpa only [j, Sum.inr.injEq, Prod.mk.injEq, true_and, Sum.inl.injEq] using he
    let get : DriverValue g → ScalarPath := Sum.elim id (fun _ => 0)
    exact (hind.precomp hj).comp (fun _ => get)
      (fun _ => measurable_id.sumElim measurable_const)
  have hB (i : Fin g) : IsPreBrownianReal
      (fun u ξ => brownianCoordinatePath e i (drivingNoise [] ξ) u) μ := by
    simpa only [hcoord] using (isBrownianReal_drivingCoord h [] i).toIsPreBrownianReal
  have hdC : ∀ s x, M.d s x ≤ M.C := fun s x =>
    (le_add_of_nonneg_left (M.hrates s x).1).trans (M.hC s x)
  exact killedDynkin_additiveNoiseSolution μ e drivingInitial measurable_drivingInitial
    (drivingNoise []) (measurable_drivingNoise []) hxW hc hB M.hF M.K M.hK M.h0
    M.hd (fun u x => (M.hrates u x).2) hdC hτ 0 t hθ hs

end KilledFounderLaw

/-- **Generation reweighting removes proliferation, Corollary 6.** Under the hypotheses of the
generation-structured master equation — probability founder law `μ₀`, `τ ≥ 0`, differentiable
potential with measurable Lipschitz gradient, measurable nonnegative rates with `b + d` bounded
above, and an independently driven binary branching gradient SDE realization — the reweighted
distribution `ρ̄ = ∑ m ≥ 0, 2 ^ (-m) ρ(m)` is finite, starts from `μ₀`, and solves
`∂ ρ̄ = L* ρ̄ - d ρ̄` weakly in time-integrated form for compactly supported `C²` tests; pairings
hold for every bounded measurable test through the pathwise reweighted empirical measure. If the
death rate vanishes, then `ρ̄ t` equals the law `p t` of the underlying non-branching SDE for all
`t`, whatever the division rate `b`: weighting each observed cell by `2 ^ (-m)` deconvolves
proliferation exactly. The founder law is already a probability measure, as in the master equation.

E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel and G. Schiebinger,
"Trajectory inference for a branching SDE model of cell differentiation via lineage tracing",
Journal of Mathematical Biology 92(5) (2026), 68, DOI 10.1007/s00285-026-02375-5,
Section 3.2, Corollary 6 and its proof. -/
public theorem generation_reweighting_removes_proliferation
    (g : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ₀ : Measure (State g)) [IsProbabilityMeasure μ₀]
    (Ψ b d : ℝ≥0 → State g → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hΨ : ∀ t, Differentiable ℝ (Ψ t))
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (hLip : ∃ K : ℝ≥0, ∀ t, LipschitzWith K (gradient (Ψ t)))
    (hb : Measurable (Function.uncurry b)) (hd : Measurable (Function.uncurry d))
    (hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x)
    (hbound : ∃ C : ℝ, ∀ t x, b t x + d t x ≤ C)
    (D : Drivers g Ω) (G : Genealogy g Ω)
    (hmodel : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    (∀ t : ℝ≥0, IsFiniteMeasure (reweightedIntensity P G t)) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ),
      Measurable θ → (∃ C : ℝ, ∀ x, |θ x| ≤ C) →
      Integrable (fun ω => ∫ x, θ x ∂reweightedEmpirical G t ω) P ∧
      (∫ x, θ x ∂reweightedIntensity P G t) =
        ∫ ω, (∫ x, θ x ∂reweightedEmpirical G t ω) ∂P) ∧
    (reweightedIntensity P G 0 = μ₀) ∧
    (∀ (t : ℝ≥0) (θ : State g → ℝ), ContDiff ℝ 2 θ → HasCompactSupport θ →
      IntervalIntegrable (fun s : ℝ => reweightedRHS P G Ψ d τ θ
        (Real.toNNReal s)) volume 0 t ∧
      (∫ x, θ x ∂reweightedIntensity P G t) =
        (∫ x, θ x ∂reweightedIntensity P G 0) +
          ∫ s in (0 : ℝ)..(t : ℝ), reweightedRHS P G Ψ d τ θ (Real.toNNReal s)) ∧
    ((∀ t x, d t x = 0) →
      ∀ t : ℝ≥0, reweightedIntensity P G t = founderDiffusionLaw P G t) := by
  obtain ⟨K, hK⟩ := hLip
  obtain ⟨C, hC⟩ := hbound
  let F (t : ℝ≥0) (x : State g) :=
    -(InnerProductSpace.toDual ℝ (State g)).symm (fderiv ℝ (Ψ t) x)
  have hFG : F = fun t x => -gradient (Ψ t) x := by
    funext t x
    exact congrArg Neg.neg ((hΨ t x).hasFDerivAt.hasGradientAt.gradient.symm)
  let M : LineageData g :=
    { F := F
      hF := by rw [hFG]; exact hgrad.neg
      K := K
      hK := by rw [hFG]; exact fun t => (hK t).neg
      h0 := by rw [hFG]; exact branching_drift_integrable_at_origin hmodel hgrad K hK
      b := b
      d := d
      hb := hb
      hd := hd
      hrates := hrates
      C := C
      hC := hC
      τ := τ }
  have hF (t : ℝ≥0) (x : State g) : M.F t x = -gradient (Ψ t) x :=
    congrFun (congrFun hFG t) x
  have hM : IsBranchingSDE P μ₀ Ψ M.b M.d M.τ D G := hmodel
  let μ := drivingLaw P D
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_drivingLaw hM
  have hCan (t : ℝ≥0) : reweightedIntensity P G t = canonicalKilledLaw μ M t :=
    reweighted_eq_canonicalKilledLaw M hF hM t
  have hFinite (t : ℝ≥0) : IsFiniteMeasure (reweightedIntensity P G t) := by
    refine ⟨?_⟩
    rw [hCan]
    have hMass : canonicalKilledLaw μ M t univ ≤ μ₀ univ := by
      calc
        _ ≤ μ univ := canonicalKilledLaw_mass μ M t
        _ = μ₀ univ := by rw [measure_univ, measure_univ]
    exact hMass.trans_lt (measure_lt_top μ₀ univ)
  have hStart (ξ : Driving g) : M.path [] ξ 0 = drivingInitial ξ := by
    change additiveNoiseSolution M.hF M.K M.hK M.h0 0 (drivingInitial ξ)
      (Real.sqrt M.τ • drivingNoise [] ξ) 0 = drivingInitial ξ
    exact additiveNoiseSolution_zero M.hF M.K M.hK M.h0 0 (drivingInitial ξ) _
  refine ⟨hFinite, ?_, ?_, ?_, ?_⟩
  · rintro t θ hθ ⟨L, hL⟩
    have hm : MeasData G := hmodel.2.2.2.2.2.1
    have hk := measurable_reweightedEmpirical G t hm
    have hmass : ∫⁻ ω, reweightedEmpirical G t ω univ ∂P ≠ ∞ := by
      rw [← Measure.bind_apply MeasurableSet.univ hk.aemeasurable, ← intensity_eq_bind G P t hm]
      exact (hFinite t).measure_univ_lt_top.ne
    rw [intensity_eq_bind G P t hm]
    exact integral_bind_of_bounded P (reweightedEmpirical G t) hk hmass θ hθ L hL
  · rw [hCan, canonicalKilledLaw]
    have hOne : founderWeight M 0 = 1 := by
      funext ξ
      simp only [founderWeight, NNReal.coe_zero, killingSurvival_zero, ENNReal.ofReal_one,
        Pi.one_apply]
    rw [hOne, withDensity_one, show (fun ξ => M.path [] ξ 0) = drivingInitial from funext hStart]
    exact (hasLaw_drivingInitial hM).map_eq
  · intro t θ hθ hs
    have hPair (u : ℝ≥0) : (∫ x, θ x ∂reweightedIntensity P G u) =
        ∫ ξ, killingSurvival M.d 0 (M.path [] ξ) u * θ (M.path [] ξ u) ∂μ := by
      rw [hCan u]
      exact integral_canonicalKilledLaw μ M u hθ.continuous.measurable
    have hR : (fun r : ℝ => reweightedRHS P G Ψ d τ θ r.toNNReal) =
        fun r => ∫ ξ, killedGeneratorAlong M.F M.d M.τ θ 0 (M.path [] ξ) r ∂μ :=
      funext (reweightedRHS_eq_expected M hF hM θ hθ)
    have hInit : (∫ x, θ x ∂reweightedIntensity P G 0) = ∫ ξ, θ (drivingInitial ξ) ∂μ := by
      rw [hPair 0]
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        change killingSurvival M.d 0 (M.path [] ξ) (0 : ℝ) * θ (M.path [] ξ 0) = _
        rw [killingSurvival_zero, one_mul, hStart ξ]
    rw [hR, hPair t, hInit]
    exact founderDynkin M hM hτ t hθ hs
  · intro hd0 t
    rw [reweightedIntensity_killed M hF hM t, founderDiffusionLaw]
    apply killedPushforward_zero
    intro ω
    have hMd (u : ℝ≥0) (x : State g) : M.d u x = 0 := hd0 u x
    simp only [integrated_rate, rateAlong, hMd, intervalIntegral.integral_zero]

end WantedExt.Biology.GenerationReweightingWanted
