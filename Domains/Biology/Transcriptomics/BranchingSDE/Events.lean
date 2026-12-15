/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.BranchingSDE.Lineage
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Survival and division along a binary lineage

The birth state and Brownian path of a cell use neither its exponential clock nor its
uniform mark. Conditioning on the birth time and path therefore reduces each event
integral to the scalar Cox law with a deterministic rate and a deterministic age cutoff.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

/-- Integrate a nonnegative test of independent variables in either order dictated by their
marginal laws; the first variable here is still represented on the original sample space.

Source: derived here. -/
theorem lintegral_comp_of_indepFun {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} {y : Ω → Y} (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (hind : IndepFun x y P) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (x ω, y ω) ∂P) = ∫⁻ ω, ∫⁻ v, f (x ω, v) ∂P.map y ∂P := by
  have : IsProbabilityMeasure (P.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy).mpr inferInstance
  rw [← lintegral_map' hf.aemeasurable (hx.prodMk hy), hind.map_prod_eq_prod_map_map hx hy,
    lintegral_prod _ hf.aemeasurable]
  exact lintegral_map' hf.lintegral_prod_right'.aemeasurable hx

section Cutoff

private lemma cutoff_nonneg {β : ℝ≥0∞} {t : ℝ≥0} (h : β ≤ (t : ℝ≥0∞)) :
    0 ≤ (t : ℝ) - β.toReal :=
  sub_nonneg.mpr (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top h)

private lemma cutoff_add {β : ℝ≥0∞} {t : ℝ≥0} (h : β ≤ (t : ℝ≥0∞)) :
    β + ENNReal.ofReal ((t : ℝ) - β.toReal) = t := by
  have hβ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  lift β to ℝ≥0 using hβ
  have hb : β ≤ t := ENNReal.coe_le_coe.mp h
  rw [ENNReal.coe_toReal, ← NNReal.coe_sub hb, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_add,
    add_tsub_cancel_of_le hb]

private lemma time_lt_event_iff {β ℓ : ℝ≥0∞} {t : ℝ≥0} (h : β ≤ (t : ℝ≥0∞)) :
    (t : ℝ≥0∞) < β + ℓ ↔ ENNReal.ofReal ((t : ℝ) - β.toReal) < ℓ := by
  rw [← cutoff_add h, ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]

private lemma event_le_time_iff {β ℓ : ℝ≥0∞} {t : ℝ≥0} (h : β ≤ (t : ℝ≥0∞)) :
    β + ℓ ≤ (t : ℝ≥0∞) ↔ ℓ ≤ ENNReal.ofReal ((t : ℝ) - β.toReal) := by
  simpa only [not_lt] using (time_lt_event_iff (ℓ := ℓ) h).not

private lemma toReal_toNNReal_eq (u : ℝ≥0∞) : u.toReal.toNNReal = u.toNNReal := by
  have he : (u.toNNReal : ℝ) = u.toReal := rfl
  rw [← he, Real.toNNReal_coe]

end Cutoff

namespace LineageData

variable {g : ℕ} (M : LineageData g)

private noncomputable def brownianIndices (a : Cell) : Finset (DriverIndex g) := by
  classical
  exact Finset.univ.image (fun i : Fin g => .inr (a, .inl i))

private lemma mem_brownianIndices {a : Cell} {i : DriverIndex g} :
    i ∈ brownianIndices a ↔ ∃ j : Fin g, i = .inr (a, .inl j) := by
  classical
  simp [brownianIndices, eq_comm]

private noncomputable def clockMarkIndices (a : Cell) : Finset (DriverIndex g) := by
  classical
  exact {Sum.inr (a, Sum.inr false), Sum.inr (a, Sum.inr true)}

private lemma mem_clockMarkIndices {a : Cell} {i : DriverIndex g} :
    i ∈ clockMarkIndices a ↔ ∃ c : Bool, i = .inr (a, .inr c) := by
  classical
  simp [clockMarkIndices, Bool.exists_bool]

private lemma disjoint_path_clockMark (a : Cell) :
    Disjoint (ancestorIndices a ∪ brownianIndices a) (clockMarkIndices (g := g) a) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hmark
  obtain ⟨c, rfl⟩ := mem_clockMarkIndices.mp hmark
  rcases Finset.mem_union.mp hi with ha | hb
  · exact Finset.disjoint_left.mp (disjoint_ancestorIndices_ownIndices a) ha
      (mem_ownIndices.mpr ⟨.inr c, rfl⟩)
  · obtain ⟨j, hj⟩ := mem_brownianIndices.mp hb
    cases hj

private lemma birth_path_depends (a : Cell) {ξ ξ' : Driving g}
    (h : ∀ i ∈ ancestorIndices a ∪ brownianIndices a, ξ i = ξ' i) :
    (M.birth a ξ, M.path a ξ) = (M.birth a ξ', M.path a ξ') := by
  classical
  have hS := M.lineageState_congr a (fun i hi => h i (Finset.mem_union_left _ hi))
  have hW : drivingNoise a ξ = drivingNoise a ξ' := by
    ext u j
    rw [drivingNoise_apply, drivingNoise_apply, drivingCoord, drivingCoord,
      h _ (Finset.mem_union_right _ (mem_brownianIndices.mpr ⟨j, rfl⟩))]
  simp only [LineageData.birth, LineageData.path, lineagePath, hS, hW]

/-- The observed birth time and entire diffusion path are independent of that cell's clock
and mark; the past is present only through the canonical birth state.

Source: derived here. -/
theorem indepFun_birth_path_clock_mark {μ : Measure (Driving g)}
    (hind : iIndepFun (fun i (ξ : Driving g) => ξ i) μ) (a : Cell) :
    IndepFun (fun ξ => (M.birth a ξ, M.path a ξ))
      (fun ξ => (drivingClock a ξ, drivingMark a ξ)) μ := by
  classical
  let _ : Inhabited (DriverValue g) := ⟨.inr (.inr 0)⟩
  refine indepFun_of_depends_finset (disjoint_path_clockMark a) hind
    ((M.measurable_birth a).prodMk (M.measurable_path a))
    ((measurable_drivingClock a).prodMk (measurable_drivingMark a))
    (fun _ _ h => M.birth_path_depends a h) ?_
  intro ξ ξ' h
  simp only [drivingClock, drivingMark, h _ (mem_clockMarkIndices.mpr ⟨false, rfl⟩),
    h _ (mem_clockMarkIndices.mpr ⟨true, rfl⟩)]

/-- The state at birth is independent of the array of fresh Brownian coordinate paths.

Source: derived here. -/
theorem indepFun_state_coords {μ : Measure (Driving g)}
    (hind : iIndepFun (fun i (ξ : Driving g) => ξ i) μ) (a : Cell) :
    IndepFun (M.lineageState a) (fun ξ i => drivingCoord a i ξ) μ := by
  classical
  let _ : Inhabited (DriverValue g) := ⟨.inr (.inr 0)⟩
  have hsub : brownianIndices a ⊆ ownIndices (g := g) a := by
    intro i hi
    obtain ⟨j, rfl⟩ := mem_brownianIndices.mp hi
    exact mem_ownIndices.mpr ⟨.inl j, rfl⟩
  apply indepFun_of_depends_finset ((disjoint_ancestorIndices_ownIndices a).mono_right hsub) hind
    (M.measurable_lineageState a) (measurable_pi_iff.2 (measurable_drivingCoord a))
    (fun _ _ h => M.lineageState_congr a h)
  intro ξ ξ' h
  funext i
  rw [drivingCoord, drivingCoord, h _ (mem_brownianIndices.mpr ⟨i, rfl⟩)]

private lemma indepFun_clock_mark {μ : Measure (Driving g)}
    (hind : iIndepFun (fun i (ξ : Driving g) => ξ i) μ) (a : Cell) :
    IndepFun (drivingClock a) (drivingMark a) μ := by
  have hn : (Sum.inr (a, Sum.inr false) : DriverIndex g) ≠ Sum.inr (a, Sum.inr true) := by simp
  have hm : Measurable (realDriver (g := g)) :=
    measurable_const.sumElim (measurable_id.sumElim measurable_const)
  exact (hind.indepFun hn).comp hm hm

private abbrev BornPath (g : ℕ) := ℝ≥0∞ × C(ℝ≥0, State g)

private noncomputable def waitTime (q : BornPath g) (e : ℝ) : ℝ≥0∞ :=
  coxFirstPoint (M.lineageRate q.1 q.2) e

private lemma measurable_waitTime : Measurable (Function.uncurry M.waitTime) := by
  change Measurable (fun p : BornPath g × ℝ =>
    coxFirstPoint (M.lineageRate p.1.1 p.1.2) p.2)
  exact measurable_coxFirstPoint_param (r := fun q : BornPath g => M.lineageRate q.1 q.2)
    M.measurable_lineageRate
    (fun q => M.lineageRate_nonneg q.1 q.2) (fun q => M.lineageRate_le q.1 q.2)

private lemma waitTime_eq (a : Cell) (ξ : Driving g) :
    M.waitTime (M.birth a ξ, M.path a ξ) (drivingClock a ξ) = M.life a ξ := rfl

open scoped Classical in
/-- Suppose the driving coordinates are mutually independent under the probability measure $\mu$,
and the clock at a cell has the unit exponential law. Write $B$ for the cell's birth time, $X$
for its path at ages since birth, and $H$ for the integrated total rate along $X$. For any
nonnegative measurable test $f$ of $(B,X)$, the expectation of the test on cells alive at time
$t$ satisfies

$$\mathbb E_{\mu}[\mathbf 1_{\mathrm{alive}(t)} f(B,X)] =
\mathbb E_{\mu}[\mathbf 1_{B\le t}\exp(-H(t-B)) f(B,X)].$$

The integrand on the right is zero for cells not yet born.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§2.2, model; §3.1, Proposition 5)][ventre2026trajectory]. -/
theorem lintegral_alive {μ : Measure (Driving g)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun i (ξ : Driving g) => ξ i) μ) (a : Cell)
    (hclock : HasLaw (drivingClock a) (expMeasure 1) μ)
    {f : ℝ≥0∞ × C(ℝ≥0, State g) → ℝ≥0∞} (hf : Measurable f) (t : ℝ≥0) :
    (∫⁻ ξ, (if M.alive a t ξ then f (M.birth a ξ, M.path a ξ) else 0) ∂μ) =
      ∫⁻ ξ, (if M.birth a ξ ≤ t then
        ENNReal.ofReal (Real.exp (-M.hazard a ξ ((t : ℝ) - (M.birth a ξ).toReal))) *
          f (M.birth a ξ, M.path a ξ) else 0) ∂μ := by
  classical
  let U (ξ : Driving g) : BornPath g := (M.birth a ξ, M.path a ξ)
  let K (p : BornPath g × ℝ) : ℝ≥0∞ :=
    if p.1.1 ≤ t ∧ (t : ℝ≥0∞) < p.1.1 + M.waitTime p.1 p.2 then f p.1 else 0
  have hU : Measurable U := (M.measurable_birth a).prodMk (M.measurable_path a)
  have hK : Measurable K := (hf.comp measurable_fst).ite
    ((measurableSet_le measurable_fst.fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.fst.add M.measurable_waitTime)))
    measurable_const
  have hInd : IndepFun U (drivingClock a) μ :=
    (M.indepFun_birth_path_clock_mark hind a).comp measurable_id measurable_fst
  have hlhs (ξ : Driving g) :
      (if M.alive a t ξ then f (M.birth a ξ, M.path a ξ) else 0) =
        K (U ξ, drivingClock a ξ) := by
    simp only [K, U, LineageData.alive, waitTime_eq]
    split_ifs with h <;> simp [h]
  rw [lintegral_congr hlhs,
    lintegral_comp_of_indepFun hU.aemeasurable hclock.aemeasurable hInd hK, hclock.map_eq]
  apply lintegral_congr
  intro ξ
  by_cases hb : M.birth a ξ ≤ (t : ℝ≥0∞)
  · let T := (t : ℝ) - (M.birth a ξ).toReal
    have hT : 0 ≤ T := cutoff_nonneg hb
    let r := M.lineageRate (M.birth a ξ) (M.path a ξ)
    let S := {e | ENNReal.ofReal T < coxFirstPoint r e}
    have hRm : Measurable r := M.measurable_lineageRate.comp
      ((measurable_const (a := U ξ)).prodMk measurable_id)
    have hS : MeasurableSet S := by
      have h := (M.measurable_waitTime).comp ((measurable_const (a := U ξ)).prodMk measurable_id)
      exact measurableSet_lt measurable_const h
    have hK' : (fun e => K (U ξ, e)) = S.indicator (fun _ => f (U ξ)) := by
      funext e
      simp only [K, U, hb, true_and, indicator_apply, S, mem_ofPred_eq, r, T,
        time_lt_event_iff hb, waitTime]
    rw [hK', lintegral_indicator_const hS,
      expMeasure_one_cox_tail hRm (M.lineageRate_nonneg _ _) (M.lineageRate_le _ _) hT,
      mul_comm, ite_eq_left hb]
    rfl
  · simp [K, U, hb]

private noncomputable def divisionPayoff (φ : ℝ≥0 × State g → ℝ≥0∞)
    (t : ℝ≥0) (p : BornPath g × (ℝ × ℝ)) : ℝ≥0∞ := by
  classical
  let ℓ := M.waitTime p.1 p.2.1
  let s := ℓ.toReal.toNNReal
  let u := p.1.1.toNNReal + s
  let y := p.1.2 s
  exact if p.1.1 ≤ t ∧ ℓ ≤ ENNReal.ofReal ((t : ℝ) - p.1.1.toReal) ∧
      p.2.2 * (M.b u y + M.d u y) < M.b u y then φ (u, y) else 0

private lemma measurable_divisionPayoff {φ : ℝ≥0 × State g → ℝ≥0∞} (hφ : Measurable φ)
    (t : ℝ≥0) : Measurable (M.divisionPayoff φ t) := by
  classical
  let T := BornPath g × (ℝ × ℝ)
  let β (p : T) := p.1.1
  let ℓ (p : T) := M.waitTime p.1 p.2.1
  let s (p : T) := (ℓ p).toReal.toNNReal
  let q (p : T) := ((β p).toNNReal + s p, p.1.2 (s p))
  have hβ : Measurable β := measurable_fst.fst
  have hℓ : Measurable ℓ := M.measurable_waitTime.comp
    (measurable_fst.prodMk measurable_snd.fst)
  have hs : Measurable s := measurable_real_toNNReal.comp hℓ.ennreal_toReal
  have hq : Measurable q := (hβ.ennreal_toNNReal.add hs).prodMk
    (measurable_path_eval.comp (hs.prodMk measurable_fst.snd))
  have hb := M.hb.comp hq
  have hd := M.hd.comp hq
  have ht : Measurable (fun p : T => ENNReal.ofReal ((t : ℝ) - (β p).toReal)) :=
    (measurable_const.sub hβ.ennreal_toReal).ennreal_ofReal
  exact (hφ.comp hq).ite ((measurableSet_le hβ measurable_const).inter
    ((measurableSet_le hℓ ht).inter
      (measurableSet_lt (measurable_snd.snd.mul (hb.add hd)) hb))) measurable_const

private lemma daughter_observation_eq_payoff (a : Cell) (c : Bool) (ξ : Driving g)
    (φ : ℝ≥0 × State g → ℝ≥0∞) (t : ℝ≥0) :
    (if M.birth (c :: a) ξ ≤ t then
        φ ((M.birth (c :: a) ξ).toNNReal, M.start (c :: a) ξ) else 0) =
      M.divisionPayoff φ t ((M.birth a ξ, M.path a ξ), (drivingClock a ξ, drivingMark a ξ)) := by
  classical
  let β := M.birth a ξ
  let ℓ := M.life a ξ
  let u := β.toNNReal + ℓ.toReal.toNNReal
  let y := M.path a ξ ℓ.toReal.toNNReal
  let S : Prop := drivingMark a ξ * (M.b u y + M.d u y) < M.b u y
  have hmark (hb : β ≠ ⊤) (hl : ℓ ≠ ⊤) : M.divides a ξ = true ↔ S := by
    change (if drivingMark a ξ *
      (M.b (β + ℓ).toNNReal (M.path a ξ ℓ.toNNReal) +
        M.d (β + ℓ).toNNReal (M.path a ξ ℓ.toNNReal)) <
        M.b (β + ℓ).toNNReal (M.path a ξ ℓ.toNNReal) then true else false) = true ↔ S
    rw [ENNReal.toNNReal_add hb hl, ← toReal_toNNReal_eq ℓ]
    change (if S then true else false) = true ↔ S
    by_cases hS : S <;> simp [hS]
  have hcut : M.birth (c :: a) ξ ≤ (t : ℝ≥0∞) ↔
      β ≤ t ∧ ℓ ≤ ENNReal.ofReal ((t : ℝ) - β.toReal) ∧ S := by
    constructor
    · intro h
      have hg : β ≠ ⊤ ∧ ℓ ≠ ⊤ ∧ M.divides a ξ = true := by
        by_contra hn
        rw [M.birth_cons, ite_eq_right hn] at h
        exact ENNReal.not_top_le_coe h
      rw [M.birth_cons, ite_eq_left hg] at h
      have hb : β ≤ (t : ℝ≥0∞) := (le_add_right le_rfl).trans h
      exact ⟨hb, (event_le_time_iff hb).mp h, (hmark hg.1 hg.2.1).mp hg.2.2⟩
    · rintro ⟨hb, hl, hm⟩
      have hb' : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
      have hl' : ℓ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
      have hg : β ≠ ⊤ ∧ ℓ ≠ ⊤ ∧ M.divides a ξ = true :=
        ⟨hb', hl', (hmark hb' hl').mpr hm⟩
      rw [M.birth_cons, ite_eq_left hg]
      exact (event_le_time_iff hb).mpr hl
  unfold divisionPayoff
  simp only [waitTime_eq]
  change (if M.birth (c :: a) ξ ≤ t then
      φ ((M.birth (c :: a) ξ).toNNReal, M.start (c :: a) ξ) else 0) =
      if β ≤ t ∧ ℓ ≤ ENNReal.ofReal ((t : ℝ) - β.toReal) ∧ S then φ (u, y) else 0
  by_cases h : β ≤ t ∧ ℓ ≤ ENNReal.ofReal ((t : ℝ) - β.toReal) ∧ S
  · have hb := ne_top_of_le_ne_top ENNReal.coe_ne_top h.1
    have hl := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2.1
    have hg : β ≠ ⊤ ∧ ℓ ≠ ⊤ ∧ M.divides a ξ = true := ⟨hb, hl, (hmark hb hl).mpr h.2.2⟩
    rw [ite_eq_left (hcut.mpr h), ite_eq_left h,
      M.birth_cons, ite_eq_left hg, M.start_cons, ite_eq_left hg, ENNReal.toNNReal_add hb hl]
    simp only [u, y, β, ℓ, toReal_toNNReal_eq]
  · rw [ite_eq_right (hcut.not.mpr h), ite_eq_right h]

/-- Suppose the driving coordinates are mutually independent under the probability measure
$\mu$, the mother's clock is unit exponential, and her mark is uniform on $[0,1]$. Write $B$
for the mother's birth time, $X$ for her age-indexed path, and $H$ for her integrated total rate.
The expected nonnegative measurable test $\varphi$ of the daughter's birth time and place,
counting only births by $t$, is the expectation of

$$\mathbf 1_{B\le t}\int_0^{t-B} b(B+s,X_s)\exp(-H(s))\varphi(B+s,X_s)\,ds.$$

The integral is counted as zero if the mother was not born by $t$.

Source: derived here for the branching model of
[E. Ventre et al., *Trajectory inference for a branching SDE model of cell differentiation
via lineage tracing* (§2.2, model; §3.1, Proposition 5)][ventre2026trajectory]. -/
theorem lintegral_daughter_birth {μ : Measure (Driving g)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun i (ξ : Driving g) => ξ i) μ) (c : Bool) (a : Cell)
    (hclock : HasLaw (drivingClock a) (expMeasure 1) μ)
    (hmark : HasLaw (drivingMark a) (volume.restrict (Icc (0 : ℝ) 1)) μ)
    {φ : ℝ≥0 × State g → ℝ≥0∞} (hφ : Measurable φ) (t : ℝ≥0) :
    (∫⁻ ξ, (if M.birth (c :: a) ξ ≤ t then
        φ ((M.birth (c :: a) ξ).toNNReal, M.start (c :: a) ξ) else 0) ∂μ) =
      ∫⁻ ξ, (if M.birth a ξ ≤ t then
        ∫⁻ s in Ioc 0 ((t : ℝ) - (M.birth a ξ).toReal),
          ENNReal.ofReal (M.b ((M.birth a ξ).toNNReal + s.toNNReal) (M.path a ξ s.toNNReal) *
            Real.exp (-M.hazard a ξ s)) *
          φ ((M.birth a ξ).toNNReal + s.toNNReal, M.path a ξ s.toNNReal) else 0) ∂μ := by
  classical
  let U (ξ : Driving g) : BornPath g := (M.birth a ξ, M.path a ξ)
  let V (ξ : Driving g) := (drivingClock a ξ, drivingMark a ξ)
  have hU : Measurable U := (M.measurable_birth a).prodMk (M.measurable_path a)
  have hV : AEMeasurable V μ := hclock.aemeasurable.prodMk hmark.aemeasurable
  have hVlaw : μ.map V = (expMeasure 1).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [(indepFun_clock_mark hind a).map_prod_eq_prod_map_map
      hclock.aemeasurable hmark.aemeasurable, hclock.map_eq, hmark.map_eq]
  simp_rw [M.daughter_observation_eq_payoff a c]
  rw [lintegral_comp_of_indepFun hU.aemeasurable hV (M.indepFun_birth_path_clock_mark hind a)
    (M.measurable_divisionPayoff hφ t), hVlaw]
  apply lintegral_congr
  intro ξ
  by_cases hb : M.birth a ξ ≤ (t : ℝ≥0∞)
  · let β := M.birth a ξ
    let T := (t : ℝ) - β.toReal
    let q (s : ℝ) := (β.toNNReal + s.toNNReal, M.path a ξ s.toNNReal)
    let b (s : ℝ) := M.b (q s).1 (q s).2
    let d (s : ℝ) := M.d (q s).1 (q s).2
    have hq : Measurable q :=
      ((measurable_const (a := β.toNNReal)).add measurable_real_toNNReal).prodMk
        (((M.path a ξ).continuous.comp continuous_real_toNNReal).measurable)
    have he := lintegral_marked_clock (b := b) (d := d) (T := T) (φ := fun s => φ (q s))
      (M.hb.comp hq) (M.hd.comp hq)
      (fun s => (M.hrates (q s).1 (q s).2).1) (fun s => (M.hrates (q s).1 (q s).2).2)
      (fun s => M.hC (q s).1 (q s).2) (cutoff_nonneg hb) (hφ.comp hq)
    have hr : b + d = M.lineageRate (M.birth a ξ) (M.path a ξ) := rfl
    rw [hr] at he
    rw [ite_eq_left hb]
    simpa only [divisionPayoff, U, waitTime, hb, true_and, LineageData.hazard,
      b, d, q, β, T] using he
  · simp [divisionPayoff, U, hb]

end LineageData

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
