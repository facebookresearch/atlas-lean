/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE
public import MathlibExt.Probability.SDE.AdditiveNoise
public import MathlibExt.Probability.Survival.CoxClockLaw
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Canonical binary lineages

Bundle the independent driving variables in one product space. A cell's state at birth depends
only on the initial coordinate and the drivers of its proper ancestors. The canonical start is
zero for cells that are never born; no value of an unborn path in the original genealogy is used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set MetaMathlibExt.Probability.SDE
open scoped ENNReal NNReal

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

/-- The founder state, or a cell together with a Brownian coordinate, clock, or mark.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
abbrev DriverIndex (g : ℕ) := Unit ⊕ (Cell × (Fin g ⊕ Bool))

/-- Values of the drivers, with the Brownian paths represented as continuous maps.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
abbrev DriverValue (g : ℕ) := C(ℝ≥0, ℝ) ⊕ (ℝ ⊕ State g)

/-- The space of all the driving variables.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
abbrev Driving (g : ℕ) := DriverIndex g → DriverValue g

section Drivers

variable {g : ℕ} {Ω : Type*}

/-- Replace each real Brownian path by its continuous version in the driver product.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def packDrivers (D : Drivers g Ω) (ω : Ω) : Driving g :=
  fun i => Sum.map liftPath id (driverFamily D i ω)

/-- The initial state stored in the first driver coordinate.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def drivingInitial (ξ : Driving g) : State g :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) id) (ξ (.inl ()))

/-- Extract a real-valued driver, returning zero for either other summand.

Source: derived here. -/
def realDriver : DriverValue g → ℝ := Sum.elim (fun _ => 0) (Sum.elim id (fun _ => 0))

/-- The exponential time-change variable at a cell.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
def drivingClock (a : Cell) (ξ : Driving g) : ℝ := realDriver (ξ (.inr (a, .inr false)))

/-- The uniform mark at a cell.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
def drivingMark (a : Cell) (ξ : Driving g) : ℝ := realDriver (ξ (.inr (a, .inr true)))

/-- One scalar continuous driving path of a cell.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def drivingCoord (a : Cell) (i : Fin g) (ξ : Driving g) : C(ℝ≥0, ℝ) :=
  Sum.elim id (fun _ => 0) (ξ (.inr (a, .inl i)))

/-- Assemble the scalar paths as a continuous Euclidean-valued driving path.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def drivingNoise (a : Cell) (ξ : Driving g) : C(ℝ≥0, State g) :=
  ⟨fun u => WithLp.toLp 2 (fun i => drivingCoord a i ξ u),
    (PiLp.continuous_toLp 2 (fun _ : Fin g => ℝ)).comp
      (continuous_pi fun i => (drivingCoord a i ξ).continuous)⟩

@[simp] lemma drivingNoise_apply (a : Cell) (ξ : Driving g) (u : ℝ≥0) (i : Fin g) :
    drivingNoise a ξ u i = drivingCoord a i ξ u := rfl

lemma measurable_drivingInitial : Measurable (drivingInitial (g := g)) :=
  (measurable_const.sumElim (measurable_const.sumElim measurable_id)).comp (measurable_pi_apply _)

private lemma measurable_realDriver : Measurable (realDriver (g := g)) :=
  measurable_const.sumElim (measurable_id.sumElim measurable_const)

lemma measurable_drivingClock (a : Cell) : Measurable (drivingClock (g := g) a) :=
  measurable_realDriver.comp (measurable_pi_apply _)

lemma measurable_drivingMark (a : Cell) : Measurable (drivingMark (g := g) a) :=
  measurable_realDriver.comp (measurable_pi_apply _)

lemma measurable_drivingCoord (a : Cell) (i : Fin g) : Measurable (drivingCoord a i) :=
  (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)

lemma measurable_drivingNoise (a : Cell) : Measurable (drivingNoise (g := g) a) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin g => ℝ)).measurable).comp
    (measurable_pi_iff.2 fun i =>
      (ContinuousMap.measurable_eval u).comp (measurable_drivingCoord a i))

@[simp] lemma drivingInitial_packDrivers (D : Drivers g Ω) (ω : Ω) :
    drivingInitial (packDrivers D ω) = D.initial ω := rfl

@[simp] lemma drivingClock_packDrivers (D : Drivers g Ω) (a : Cell) (ω : Ω) :
    drivingClock a (packDrivers D ω) = D.clock a ω := rfl

@[simp] lemma drivingMark_packDrivers (D : Drivers g Ω) (a : Cell) (ω : Ω) :
    drivingMark a (packDrivers D ω) = D.mark a ω := rfl

@[simp] lemma drivingCoord_packDrivers (D : Drivers g Ω) (a : Cell) (i : Fin g) (ω : Ω) :
    drivingCoord a i (packDrivers D ω) = liftPath (fun u => D.brownian a u ω i) := rfl

variable [MeasurableSpace Ω]

variable {P : Measure Ω} {μ₀ : Measure (State g)} {D : Drivers g Ω} {G : Genealogy g Ω}
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ : ℝ}

/-- The packed driver family is almost everywhere measurable, even when a scalar Brownian motion
is not measurable at every exceptional sample.

Source: derived here. -/
theorem aemeasurable_packDrivers (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    AEMeasurable (packDrivers D) P := by
  apply aemeasurable_pi_iff.2
  rintro (_ | ⟨a, i | c⟩)
  · exact measurable_inr.comp_aemeasurable (measurable_inr.comp_aemeasurable h.1.aemeasurable)
  · exact measurable_inl.comp_aemeasurable (aemeasurable_liftPath (h.2.1 a i).aemeasurable)
  · cases c
    · exact measurable_inr.comp_aemeasurable
        (measurable_inl.comp_aemeasurable (h.2.2.1 a).aemeasurable)
    · exact measurable_inr.comp_aemeasurable
        (measurable_inl.comp_aemeasurable (h.2.2.2.1 a).aemeasurable)

/-- Independence survives replacing each coordinate by its continuous path representative.

Source: derived here. -/
theorem iIndepFun_packDrivers (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    iIndepFun (fun i ω => packDrivers D ω i) P :=
  h.2.2.2.2.1.comp (fun _ => Sum.map liftPath id)
    (fun _ => measurable_liftPath.sumMap measurable_id)

/-- Pushforward to the measurable product of fields.

Source: derived here. -/
noncomputable def drivingLaw (P : Measure Ω) (D : Drivers g Ω) : Measure (Driving g) :=
  P.map (packDrivers D)

lemma isProbabilityMeasure_drivingLaw [IsProbabilityMeasure P]
    (h : IsBranchingSDE P μ₀ Ψ b d τ D G) : IsProbabilityMeasure (drivingLaw P D) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_packDrivers h)).2 inferInstance

lemma map_drivingLaw {Y : Type*} [MeasurableSpace Y] {f : Driving g → Y}
    (h : IsBranchingSDE P μ₀ Ψ b d τ D G) (hf : Measurable f) :
    (drivingLaw P D).map f = P.map (f ∘ packDrivers D) :=
  AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (aemeasurable_packDrivers h)

/-- The packed coordinates have the product of their individual laws.

Source: derived here. -/
theorem drivingLaw_eq_infinitePi (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    drivingLaw P D = Measure.infinitePi (fun i => P.map (fun ω => packDrivers D ω i)) :=
  (iIndepFun_packDrivers h).map_fun_eq_infinitePi_map₀ (aemeasurable_packDrivers h)

/-- On the canonical sample space the coordinate projections are jointly independent.

Source: derived here. -/
theorem iIndepFun_drivingLaw [IsProbabilityMeasure P] (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    iIndepFun (fun i (ξ : Driving g) => ξ i) (drivingLaw P D) := by
  have hP (i : DriverIndex g) : IsProbabilityMeasure (P.map (fun ω => packDrivers D ω i)) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp_aemeasurable
      (aemeasurable_packDrivers h))).2 inferInstance
  rw [drivingLaw_eq_infinitePi h]
  exact iIndepFun_infinitePi (fun _ => measurable_id)

lemma hasLaw_drivingInitial (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    HasLaw (drivingInitial (g := g)) μ₀ (drivingLaw P D) := by
  refine ⟨measurable_drivingInitial.aemeasurable, ?_⟩
  rw [map_drivingLaw h measurable_drivingInitial]
  simpa only [Function.comp_def, drivingInitial_packDrivers] using h.1.map_eq

lemma hasLaw_drivingClock (h : IsBranchingSDE P μ₀ Ψ b d τ D G) (a : Cell) :
    HasLaw (drivingClock a) (expMeasure 1) (drivingLaw P D) := by
  refine ⟨(measurable_drivingClock a).aemeasurable, ?_⟩
  rw [map_drivingLaw h (measurable_drivingClock a)]
  simpa only [Function.comp_def, drivingClock_packDrivers] using (h.2.2.1 a).map_eq

lemma hasLaw_drivingMark (h : IsBranchingSDE P μ₀ Ψ b d τ D G) (a : Cell) :
    HasLaw (drivingMark a) (volume.restrict (Icc (0 : ℝ) 1)) (drivingLaw P D) := by
  refine ⟨(measurable_drivingMark a).aemeasurable, ?_⟩
  rw [map_drivingLaw h (measurable_drivingMark a)]
  simpa only [Function.comp_def, drivingMark_packDrivers] using (h.2.2.2.1 a).map_eq

/-- Every canonical scalar driver is Brownian under the packed law.

Source: derived here. -/
theorem isBrownianReal_drivingCoord (h : IsBranchingSDE P μ₀ Ψ b d τ D G) (a : Cell) (i : Fin g) :
    IsBrownianReal (fun t ξ => drivingCoord a i ξ t) (drivingLaw P D) := by
  have hB := h.2.1 a i
  refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ξ => (drivingCoord a i ξ).continuous⟩
  have hm : Measurable (fun ξ : Driving g => I.restrict (fun t => drivingCoord a i ξ t)) :=
    I.measurable_restrict.comp <| measurable_pi_iff.2 fun t =>
      (ContinuousMap.measurable_eval t).comp (measurable_drivingCoord a i)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [map_drivingLaw h hm]
  refine (Measure.map_congr ?_).trans (hB.hasLaw I).map_eq
  filter_upwards [hB.cont] with ω hc
  change I.restrict (fun t => drivingCoord a i (packDrivers D ω) t) = _
  rw [drivingCoord_packDrivers, liftPath_of_continuous _ hc]
  rfl

/-- The packed vector path agrees with the original driver at all ages, almost surely.

Source: derived here. -/
theorem ae_drivingNoise_packDrivers (h : IsBranchingSDE P μ₀ Ψ b d τ D G) :
    ∀ᵐ ω ∂P, ∀ a : Cell, ∀ t : ℝ≥0, drivingNoise a (packDrivers D ω) t = D.brownian a t ω := by
  rw [ae_all_iff]
  intro a
  have hc : ∀ᵐ ω ∂P, ∀ i : Fin g, Continuous (fun t => D.brownian a t ω i) :=
    ae_all_iff.mpr (fun i => (h.2.1 a i).cont)
  filter_upwards [hc] with ω hω
  intro t
  ext i
  rw [drivingNoise_apply, drivingCoord_packDrivers, liftPath_of_continuous _ (hω i)]
  rfl

end Drivers

section Dependency

variable {g : ℕ}

/-- The random inputs assigned to the given cell, excluding those of its ancestors.

Source: derived here. -/
noncomputable def ownIndices (a : Cell) : Finset (DriverIndex g) := by
  classical
  exact Finset.univ.image (fun j : Fin g ⊕ Bool => .inr (a,j))

lemma mem_ownIndices {a : Cell} {i : DriverIndex g} :
    i ∈ ownIndices a ↔ ∃ j : Fin g ⊕ Bool, i = .inr (a,j) := by
  classical
  simp [ownIndices, eq_comm]

/-- For a daughter, add the mother's own inputs to the inputs needed at her birth.

Source: derived here. -/
noncomputable def ancestorIndices : Cell → Finset (DriverIndex g)
  | [] => {Sum.inl ()}
  | _ :: a => by
    classical
    exact ancestorIndices a ∪ ownIndices a

private lemma ancestor_driver_shorter (a : Cell) {b : Cell} {j : Fin g ⊕ Bool}
    (h : Sum.inr (b, j) ∈ ancestorIndices (g := g) a) : b.length < a.length := by
  classical
  induction a with
  | nil => simp [ancestorIndices] at h
  | cons c a ih =>
    have h' : Sum.inr (b, j) ∈ ancestorIndices a ∨ Sum.inr (b, j) ∈ ownIndices a := by
      simpa only [ancestorIndices, Finset.mem_union] using h
    rcases h' with h' | h'
    · exact (ih h').trans (by simp)
    · obtain ⟨q, he⟩ := mem_ownIndices.mp h'
      have hb : b = a := congrArg Prod.fst (Sum.inr.inj he)
      simp [hb]

/-- Proper ancestors have smaller depth, so none of the child's own indices is among theirs.

Source: derived here. -/
theorem disjoint_ancestorIndices_ownIndices (a : Cell) :
    Disjoint (ancestorIndices (g := g) a) (ownIndices a) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi ho
  obtain ⟨q, rfl⟩ := mem_ownIndices.mp ho
  exact (lt_irrefl _) (ancestor_driver_shorter a hi)

lemma drivingNoise_congr (a : Cell) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ownIndices a, ξ i = ξ' i) : drivingNoise a ξ = drivingNoise a ξ' := by
  ext u j
  rw [drivingNoise_apply, drivingNoise_apply, drivingCoord, drivingCoord,
    h _ (mem_ownIndices.mpr ⟨.inl j, rfl⟩)]

/-- Observable functions of disjoint finite sets of independent coordinates are independent.

Source: derived here. -/
theorem indepFun_of_depends_finset {I V X Y : Type*} [Inhabited V]
    [MeasurableSpace V] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (I → V)} {S T : Finset I} (hST : Disjoint S T)
    (hind : iIndepFun (fun i (ξ : I → V) => ξ i) μ) {f : (I → V) → X} {h : (I → V) → Y}
    (hf : Measurable f) (hh : Measurable h)
    (hS : ∀ ξ ξ', (∀ i ∈ S, ξ i = ξ' i) → f ξ = f ξ')
    (hT : ∀ ξ ξ', (∀ i ∈ T, ξ i = ξ' i) → h ξ = h ξ') : IndepFun f h μ := by
  classical
  let extend (A : Finset I) (u : A → V) (i : I) : V :=
    if hi : i ∈ A then u ⟨i, hi⟩ else default
  have hm (A : Finset I) : Measurable (extend A) := by
    apply measurable_pi_iff.2
    intro i
    by_cases hi : i ∈ A
    · simpa only [extend, dite_eq_left hi] using measurable_pi_apply (⟨i, hi⟩ : A)
    · simpa only [extend, dite_eq_right hi] using
        (measurable_const : Measurable (fun _ : A → V => (default : V)))
  have hi := (hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)).comp
    (hf.comp (hm S)) (hh.comp (hm T))
  refine hi.congr (ae_of_all _ ?_) (ae_of_all _ ?_)
  · intro ξ
    exact hS _ _ (fun i hi => by simp only [extend, dite_eq_left hi])
  · intro ξ
    exact hT _ _ (fun i hi => by simp only [extend, dite_eq_left hi])

end Dependency

/-- The coefficients of a branching diffusion and their measurability and growth assumptions.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
structure LineageData (g : ℕ) where
  /-- The drift of a cell as a function of absolute time. -/
  F : ℝ≥0 → State g → State g
  hF : Measurable (Function.uncurry F)
  /-- A common spatial Lipschitz bound. -/
  K : ℝ≥0
  hK : ∀ t, LipschitzWith K (F t)
  h0 : ∀ T : ℝ≥0, IntervalIntegrable (fun r : ℝ => F r.toNNReal 0) volume 0 T
  /-- The division rate. -/
  b : ℝ≥0 → State g → ℝ
  /-- The death rate. -/
  d : ℝ≥0 → State g → ℝ
  hb : Measurable (Function.uncurry b)
  hd : Measurable (Function.uncurry d)
  hrates : ∀ t x, 0 ≤ b t x ∧ 0 ≤ d t x
  /-- A common upper bound on the total rate. -/
  C : ℝ
  hC : ∀ t x, b t x + d t x ≤ C
  /-- The diffusion covariance scale. -/
  τ : ℝ

/-- Birth time (possibly infinite) and position of a cell.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
abbrev BirthState (g : ℕ) := ℝ≥0∞ × State g

namespace LineageData

variable {g : ℕ} (M : LineageData g)

/-- Solve the additive-noise equation at this birth state using the cell's own noise.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def lineagePath (a : Cell) (q : BirthState g × Driving g) : C(ℝ≥0, State g) :=
  additiveNoiseSolution M.hF M.K M.hK M.h0 q.1.1.toNNReal q.1.2
    (Real.sqrt M.τ • drivingNoise a q.2)

lemma measurable_lineagePath (a : Cell) : Measurable (M.lineagePath a) := by
  have hw : Measurable (fun q : BirthState g × Driving g => Real.sqrt M.τ • drivingNoise a q.2) :=
    measurable_const (a := Real.sqrt M.τ) |>.smul ((measurable_drivingNoise a).comp measurable_snd)
  exact (measurable_additiveNoiseSolution M.hF M.K M.hK M.h0).comp
    (measurable_fst.fst.ennreal_toNNReal.prodMk (measurable_fst.snd.prodMk hw))

lemma measurable_path_eval : Measurable (fun p : ℝ≥0 × C(ℝ≥0, State g) => p.2 p.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun p => p.continuous) ContinuousMap.measurable_eval

/-- The total rate along a continuous path started at absolute time `β`.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
def lineageRate (β : ℝ≥0∞) (X : C(ℝ≥0, State g)) (r : ℝ) : ℝ :=
  M.b (β.toNNReal + r.toNNReal) (X r.toNNReal) + M.d (β.toNNReal + r.toNNReal) (X r.toNNReal)

lemma measurable_lineageRate :
    Measurable (fun p : (ℝ≥0∞ × C(ℝ≥0, State g)) × ℝ => M.lineageRate p.1.1 p.1.2 p.2) := by
  have hu := measurable_real_toNNReal.comp
    (measurable_snd : Measurable (Prod.snd : (ℝ≥0∞ × C(ℝ≥0, State g)) × ℝ → ℝ))
  have hX := measurable_path_eval.comp (hu.prodMk measurable_fst.snd)
  have hp := (measurable_fst.fst.ennreal_toNNReal.add hu).prodMk hX
  exact (M.hb.comp hp).add (M.hd.comp hp)

lemma lineageRate_nonneg (β : ℝ≥0∞) (X : C(ℝ≥0, State g)) (r : ℝ) : 0 ≤ M.lineageRate β X r :=
  add_nonneg (M.hrates _ _).1 (M.hrates _ _).2

lemma lineageRate_le (β : ℝ≥0∞) (X : C(ℝ≥0, State g)) (r : ℝ) :
    M.lineageRate β X r ≤ M.C := M.hC _ _

/-- The waiting time obtained by thresholding the integrated total rate.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def lineageLifetime (a : Cell) (q : BirthState g × Driving g) : ℝ≥0∞ :=
  coxFirstPoint (M.lineageRate q.1.1 (M.lineagePath a q)) (drivingClock a q.2)

lemma measurable_lineageLifetime (a : Cell) : Measurable (M.lineageLifetime a) := by
  have hcox := measurable_coxFirstPoint_param
    (r := fun q : ℝ≥0∞ × C(ℝ≥0, State g) => M.lineageRate q.1 q.2)
    M.measurable_lineageRate (fun q => M.lineageRate_nonneg q.1 q.2)
    (fun q => M.lineageRate_le q.1 q.2)
  exact hcox.comp ((measurable_fst.fst.prodMk (M.measurable_lineagePath a)).prodMk
    ((measurable_drivingClock a).comp measurable_snd))

/-- Absolute time and position used to evaluate the mark at a finite event.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def eventState (a : Cell) (q : BirthState g × Driving g) : ℝ≥0 × State g :=
  ((q.1.1 + M.lineageLifetime a q).toNNReal, M.lineagePath a q (M.lineageLifetime a q).toNNReal)

private lemma measurable_eventState (a : Cell) : Measurable (M.eventState a) :=
  (measurable_fst.fst.add (M.measurable_lineageLifetime a)).ennreal_toNNReal.prodMk
    (measurable_path_eval.comp ((M.measurable_lineageLifetime a).ennreal_toNNReal.prodMk
      (M.measurable_lineagePath a)))

/-- The mark decides division by the model's multiplicative threshold.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def lineageDivides (a : Cell) (q : BirthState g × Driving g) : Bool := by
  classical
  let e := M.eventState a q
  exact if drivingMark a q.2 * (M.b e.1 e.2 + M.d e.1 e.2) < M.b e.1 e.2 then true else false

lemma measurable_lineageDivides (a : Cell) : Measurable (M.lineageDivides a) := by
  classical
  have hb := M.hb.comp (M.measurable_eventState a)
  have hd := M.hd.comp (M.measurable_eventState a)
  exact measurable_const.ite
    (measurableSet_lt (((measurable_drivingMark a).comp measurable_snd).mul (hb.add hd)) hb)
    measurable_const

/-- The next birth state along an address, with a distinguished state for no birth.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def daughterState (a : Cell) (q : BirthState g × Driving g) : BirthState g := by
  classical
  let ℓ := M.lineageLifetime a q
  exact if q.1.1 ≠ ⊤ ∧ ℓ ≠ ⊤ ∧ M.lineageDivides a q = true then
    (q.1.1 + ℓ, M.lineagePath a q ℓ.toNNReal) else (⊤, 0)

private lemma measurable_daughterState (a : Cell) : Measurable (M.daughterState a) := by
  classical
  have hℓ := M.measurable_lineageLifetime a
  have hX := M.measurable_lineagePath a
  refine ((measurable_fst.fst.add hℓ).prodMk
    (measurable_path_eval.comp (hℓ.ennreal_toNNReal.prodMk hX))).ite ?_ measurable_const
  exact ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage measurable_fst.fst).compl.inter
    (((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hℓ).compl.inter
      ((measurableSet_singleton true).preimage (M.measurable_lineageDivides a)))

/-- The canonical state at birth, recursing from a mother to either daughter.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def lineageState : Cell → Driving g → BirthState g
  | [], ξ => (0, drivingInitial ξ)
  | _ :: a, ξ => M.daughterState a (lineageState a ξ, ξ)

lemma measurable_lineageState (a : Cell) : Measurable (M.lineageState a) := by
  induction a with
  | nil => exact measurable_const.prodMk measurable_drivingInitial
  | cons c a ih => exact (M.measurable_daughterState a).comp (ih.prodMk measurable_id)

private lemma drivingClock_congr (a : Cell) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ownIndices a, ξ i = ξ' i) : drivingClock a ξ = drivingClock a ξ' := by
  rw [drivingClock, drivingClock, h _ (mem_ownIndices.mpr ⟨.inr false, rfl⟩)]

private lemma drivingMark_congr (a : Cell) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ownIndices a, ξ i = ξ' i) : drivingMark a ξ = drivingMark a ξ' := by
  rw [drivingMark, drivingMark, h _ (mem_ownIndices.mpr ⟨.inr true, rfl⟩)]

private lemma daughterState_congr (a : Cell) (y : BirthState g) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ownIndices a, ξ i = ξ' i) :
    M.daughterState a (y, ξ) = M.daughterState a (y, ξ') := by
  have hX : M.lineagePath a (y, ξ) = M.lineagePath a (y, ξ') := by
    simp only [lineagePath, drivingNoise_congr a h]
  have hℓ : M.lineageLifetime a (y, ξ) = M.lineageLifetime a (y, ξ') := by
    simp only [lineageLifetime, hX, drivingClock_congr a h]
  have hd : M.lineageDivides a (y, ξ) = M.lineageDivides a (y, ξ') := by
    simp only [lineageDivides, eventState, hℓ, hX, drivingMark_congr a h]
    split_ifs with he <;> simp [he]
  simp only [daughterState, hℓ, hX, hd]

/-- Changing any inputs outside the proper ancestry cannot change the state at birth.

Source: derived here. -/
theorem lineageState_congr (a : Cell) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ancestorIndices a, ξ i = ξ' i) : M.lineageState a ξ = M.lineageState a ξ' := by
  classical
  induction a with
  | nil =>
    have hroot := h (.inl ()) (by simp [ancestorIndices])
    simp only [lineageState, drivingInitial, hroot]
  | cons c a ih =>
    have hs : M.lineageState a ξ = M.lineageState a ξ' := ih fun i hi =>
      h i (by simp only [ancestorIndices, Finset.mem_union]; exact Or.inl hi)
    have ho : ∀ i ∈ ownIndices a, ξ i = ξ' i := fun i hi =>
      h i (by simp only [ancestorIndices, Finset.mem_union]; exact Or.inr hi)
    simp only [lineageState, hs]
    exact M.daughterState_congr a _ ho

/-- Canonical time of birth.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def birth (a : Cell) (ξ : Driving g) : ℝ≥0∞ := (M.lineageState a ξ).1

/-- Canonical starting position, defined to be zero when a daughter is not born.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def start (a : Cell) (ξ : Driving g) : State g := (M.lineageState a ξ).2

/-- Canonical continuous position path, parametrized by age.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def path (a : Cell) (ξ : Driving g) : C(ℝ≥0, State g) :=
  M.lineagePath a (M.lineageState a ξ, ξ)

/-- The canonical time since birth until the event.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def life (a : Cell) (ξ : Driving g) : ℝ≥0∞ :=
  M.lineageLifetime a (M.lineageState a ξ, ξ)

/-- The canonical mark test, relevant only at a finite lifetime.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def divides (a : Cell) (ξ : Driving g) : Bool :=
  M.lineageDivides a (M.lineageState a ξ, ξ)

/-- The integrated hazard of a cell of canonical birth time and path.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def hazard (a : Cell) (ξ : Driving g) (u : ℝ) : ℝ :=
  integratedIntensity (M.lineageRate (M.birth a ξ) (M.path a ξ)) u

/-- A canonical cell is alive from its birth, excluding the event time.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
def alive (a : Cell) (t : ℝ≥0) (ξ : Driving g) : Prop :=
  M.birth a ξ ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < M.birth a ξ + M.life a ξ

/-- The canonical position at observation time `t`.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
noncomputable def pos (a : Cell) (t : ℝ≥0) (ξ : Driving g) : State g :=
  M.path a ξ ((t : ℝ) - (M.birth a ξ).toReal).toNNReal

@[simp] lemma birth_nil (ξ : Driving g) : M.birth [] ξ = 0 := rfl

@[simp] lemma start_nil (ξ : Driving g) : M.start [] ξ = drivingInitial ξ := rfl

lemma birth_cons (c : Bool) (a : Cell) (ξ : Driving g) :
    M.birth (c :: a) ξ = if M.birth a ξ ≠ ⊤ ∧ M.life a ξ ≠ ⊤ ∧ M.divides a ξ = true
      then M.birth a ξ + M.life a ξ else ⊤ := by
  classical
  unfold birth life divides
  rw [lineageState, daughterState]
  split_ifs <;> rfl

lemma start_cons (c : Bool) (a : Cell) (ξ : Driving g) :
    M.start (c :: a) ξ = if M.birth a ξ ≠ ⊤ ∧ M.life a ξ ≠ ⊤ ∧ M.divides a ξ = true
      then M.path a ξ (M.life a ξ).toNNReal else 0 := by
  classical
  unfold start birth life divides path
  rw [lineageState, daughterState]
  split_ifs <;> rfl

lemma measurable_birth (a : Cell) : Measurable (M.birth a) := (M.measurable_lineageState a).fst

lemma measurable_start (a : Cell) : Measurable (M.start a) := (M.measurable_lineageState a).snd

lemma measurable_path (a : Cell) : Measurable (M.path a) :=
  (M.measurable_lineagePath a).comp ((M.measurable_lineageState a).prodMk measurable_id)

lemma measurable_life (a : Cell) : Measurable (M.life a) :=
  (M.measurable_lineageLifetime a).comp ((M.measurable_lineageState a).prodMk measurable_id)

lemma measurable_divides (a : Cell) : Measurable (M.divides a) :=
  (M.measurable_lineageDivides a).comp ((M.measurable_lineageState a).prodMk measurable_id)

end LineageData

section Identification

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ : Measure (State g)}
  {Ψ b d : ℝ≥0 → State g → ℝ} {τ : ℝ} {D : Drivers g Ω} {G : Genealogy g Ω}

/-- The founder's drift integral and uniform spatial Lipschitzness give the drift condition
at the origin, without any integrability hypothesis on the founder law.

Source: derived here. -/
theorem branching_drift_integrable_at_origin (h : IsBranchingSDE P μ₀ Ψ b d τ D G)
    (hgrad : Measurable (fun p : ℝ≥0 × State g => gradient (Ψ p.1) p.2))
    (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (gradient (Ψ t))) (T : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => -gradient (Ψ r.toNNReal) 0) volume 0 T := by
  obtain ⟨_, _, _, _, _, _, ha⟩ := h
  obtain ⟨ω, hroot, _, _, _, hω⟩ := ha.exists
  have hX := hω [] (by simp [hroot])
  have hi : IntervalIntegrable (fun r : ℝ => gradient (Ψ r.toNNReal) 0) volume 0 T := by
    apply integrable_at_origin_of_path hgrad K hK hX.1
    simpa [hroot] using (hX.2.1 T).1
  exact hi.neg

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
private lemma identify_born (M : LineageData g) (hF : ∀ t x, M.F t x = -gradient (Ψ t) x)
    (ω : Ω) (a : Cell) (hW : ∀ u, drivingNoise a (packDrivers D ω) u = D.brownian a u ω)
    (hb : G.birth a ω = M.birth a (packDrivers D ω))
    (hx : G.path a ω 0 = M.start a (packDrivers D ω))
    (hc : Continuous (G.path a ω))
    (hX : ∀ u : ℝ≥0, G.path a ω u = G.path a ω 0 -
      (∫ r in (0 : ℝ)..(u : ℝ), gradient (Ψ ((G.birth a ω).toNNReal + r.toNNReal))
        (G.path a ω r.toNNReal)) + Real.sqrt M.τ • (D.brownian a u ω - D.brownian a 0 ω))
    (hL : ∀ u : ℝ≥0, (u : ℝ≥0∞) < G.lifetime a ω ↔ hazard M.b M.d G a ω u < D.clock a ω)
    (hMark : G.lifetime a ω ≠ ⊤ →
      let t := (G.birth a ω + G.lifetime a ω).toNNReal
      let x := G.path a ω (G.lifetime a ω).toNNReal
      (G.divides a ω = true ↔ D.mark a ω * (M.b t x + M.d t x) < M.b t x)) :
    (∀ u, G.path a ω u = M.path a (packDrivers D ω) u) ∧
      G.lifetime a ω = M.life a (packDrivers D ω) ∧
      (G.lifetime a ω ≠ ⊤ → G.divides a ω = M.divides a (packDrivers D ω)) := by
  let ξ := packDrivers D ω
  let Y : C(ℝ≥0, State g) := ⟨G.path a ω, hc⟩
  have hp : M.path a ξ = Y := by
    change additiveNoiseSolution M.hF M.K M.hK M.h0 (M.birth a ξ).toNNReal (M.start a ξ)
      (Real.sqrt M.τ • drivingNoise a ξ) = Y
    rw [← hb, ← hx]
    apply additiveNoiseSolution_unique M.hF M.K M.hK M.h0
    intro u
    change G.path a ω u = G.path a ω 0 +
      ((Real.sqrt M.τ • drivingNoise a ξ) u - (Real.sqrt M.τ • drivingNoise a ξ) 0) +
      ∫ r in (0 : ℝ)..(u : ℝ), M.F ((G.birth a ω).toNNReal + r.toNNReal) (G.path a ω r.toNNReal)
    have hW' (v : ℝ≥0) : drivingNoise a ξ v = D.brownian a v ω := hW v
    simp only [ContinuousMap.smul_apply, hW', hF, intervalIntegral.integral_neg, ← smul_sub]
    rw [hX u]
    abel
  have hβ : M.birth a ξ = G.birth a ω := hb.symm
  have hpath (u : ℝ≥0) : M.path a ξ u = G.path a ω u := by rw [hp]; rfl
  have hℓ : G.lifetime a ω = M.life a ξ := by
    change G.lifetime a ω = coxFirstPoint (M.lineageRate (M.birth a ξ) (M.path a ξ))
      (drivingClock a (packDrivers D ω))
    rw [drivingClock_packDrivers]
    have hr : Measurable (M.lineageRate (M.birth a ξ) (M.path a ξ)) :=
      M.measurable_lineageRate.comp
        ((measurable_const (a := (M.birth a ξ, M.path a ξ))).prodMk measurable_id)
    apply lifetime_eq_coxFirstPoint hr (M.lineageRate_nonneg _ _) (M.lineageRate_le _ _)
    intro u
    simpa only [integratedIntensity, LineageData.lineageRate, hβ, hpath, hazard] using hL u
  refine ⟨fun u => (hpath u).symm, hℓ, fun hn => ?_⟩
  have hE : M.eventState a (M.lineageState a ξ, ξ) =
      ((G.birth a ω + G.lifetime a ω).toNNReal, G.path a ω (G.lifetime a ω).toNNReal) := by
    change ((M.birth a ξ + M.life a ξ).toNNReal, M.path a ξ (M.life a ξ).toNNReal) = _
    rw [hβ, ← hℓ, hpath]
  apply Bool.eq_iff_iff.mpr
  have hMark' := hMark hn
  dsimp only [] at hMark'
  rw [hMark']
  change _ ↔ M.lineageDivides a (M.lineageState a ξ, ξ) = true
  unfold LineageData.lineageDivides
  rw [hE]
  change _ ↔ (if D.mark a ω * _ < _ then true else false) = true
  split_ifs with hp <;> simp [hp]

omit [IsProbabilityMeasure P] in
/-- The canonical lineage matches the original realization almost surely. For a cell not yet
born, only equality of the infinite birth times is asserted.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§3.2, model and Proposition 5)][ventre2026trajectory]. -/
theorem ae_lineage (M : LineageData g) (hF : ∀ t x, M.F t x = -gradient (Ψ t) x)
    (hmodel : IsBranchingSDE P μ₀ Ψ M.b M.d M.τ D G) :
    ∀ᵐ ω ∂P, ∀ a : Cell,
      G.birth a ω = M.birth a (packDrivers D ω) ∧
      (G.birth a ω ≠ ⊤ →
        G.path a ω 0 = M.start a (packDrivers D ω) ∧
        (∀ u, G.path a ω u = M.path a (packDrivers D ω) u) ∧
        G.lifetime a ω = M.life a (packDrivers D ω) ∧
        (G.lifetime a ω ≠ ⊤ → G.divides a ω = M.divides a (packDrivers D ω))) := by
  classical
  have hNoise := ae_drivingNoise_packDrivers hmodel
  obtain ⟨_, _, _, _, _, _, hraw⟩ := hmodel
  filter_upwards [hraw, hNoise] with ω hω hW
  obtain ⟨hroot, hstart, hbirth, hchild, hcell⟩ := hω
  let ξ := packDrivers D ω
  have step (a : Cell) (hb : G.birth a ω = M.birth a ξ) (hx : G.path a ω 0 = M.start a ξ)
      (hn : G.birth a ω ≠ ⊤) := by
    obtain ⟨hc, hX, hL, hMark⟩ := hcell a hn
    exact identify_born M hF ω a (hW a) hb hx hc (fun u => (hX u).2) hL hMark
  intro a
  induction a with
  | nil =>
    have hb : G.birth [] ω = M.birth [] ξ := by simpa only [LineageData.birth_nil] using hroot
    have hx : G.path [] ω 0 = M.start [] ξ := by
      simpa only [LineageData.start_nil, ξ, drivingInitial_packDrivers] using hstart
    exact ⟨hb, fun hn => ⟨hx, step [] hb hx hn⟩⟩
  | cons c a ih =>
    have ha : G.birth a ω = M.birth a ξ := ih.1
    have hb : G.birth (c :: a) ω = M.birth (c :: a) ξ := by
      rw [hbirth, M.birth_cons, ← ha]
      by_cases hba : G.birth a ω = ⊤
      · simp [hba]
      · obtain ⟨_, _, hℓ, hd⟩ := ih.2 hba
        have he : G.lifetime a ω = M.life a ξ := hℓ
        rw [← he]
        by_cases hla : G.lifetime a ω = ⊤
        · simp [hla]
        · have hd' : G.divides a ω = M.divides a ξ := hd hla
          rw [← hd']
    refine ⟨hb, fun hn => ?_⟩
    have ht : G.birth a ω ≠ ⊤ ∧ G.lifetime a ω ≠ ⊤ ∧ G.divides a ω = true := by
      by_contra ht
      exact hn ((hbirth a c).trans (ite_eq_right ht))
    obtain ⟨_, hp, hℓ, hd⟩ := ih.2 ht.1
    have he : G.lifetime a ω = M.life a ξ := hℓ
    have hd' : G.divides a ω = M.divides a ξ := hd ht.2.1
    have hp' (u : ℝ≥0) : G.path a ω u = M.path a ξ u := hp u
    have hx : G.path (c :: a) ω 0 = M.start (c :: a) ξ := by
      rw [M.start_cons, ← ha, ← he, ← hd', ite_eq_left ht, ← hp']
      exact hchild a c hn
    exact ⟨hx, step (c :: a) hb hx hn⟩

end Identification

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
