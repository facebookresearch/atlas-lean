/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Brownian motion restarted at a stopping time

For a stopped event $A$, partition its finite-time part by the ceiling of the stopping time
on a grid. On each cell the deterministic Markov property gives the same future law. Continuity
passes the identity to the actual stopping time for bounded continuous tests on finitely many
coordinates. Uniqueness of the projective limit then gives the identity for the whole path.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExt.Probability.BrownianStrongMarkovWanted

namespace Restart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private abbrev past (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) :=
  Filtration.natural B fun t ↦ (hm t).stronglyMeasurable
private abbrev path (B : ℝ≥0 → Ω → ℝ) (ω : Ω) := fun t ↦ B t ω
private def future (B : ℝ≥0 → Ω → ℝ) (r : Ω → ℝ≥0) (ω : Ω) :=
  fun t ↦ B (r ω + t) ω - B (r ω) ω

private lemma future_meas (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {r : Ω → ℝ≥0} (hr : Measurable r) : Measurable (future B r) := by
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  exact measurable_pi_iff.2 fun t ↦ (hj.comp ((hr.add_const t).prodMk measurable_id)).sub
    (hj.comp (hr.prodMk measurable_id))

private noncomputable def idx (T : Ω → WithTop ℝ≥0) (d : ℝ≥0) (ω : Ω) := ⌈(T ω).untopA * d⌉₊
private def finiteEvent (T : Ω → WithTop ℝ≥0) := {ω | T ω ≠ ⊤}
private def cell (A : Set Ω) (T : Ω → WithTop ℝ≥0) (d : ℝ≥0) (k : ℕ) :=
  (A ∩ finiteEvent T) ∩ {ω | idx T d ω = k}

private lemma cell_meas {ℱ : Filtration ℝ≥0 m} {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime ℱ T) {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A)
    {d : ℝ≥0} (hd : 0 < d) (k : ℕ) : MeasurableSet[ℱ (k / d)] (cell A T d k) := by
  let E := A ∩ finiteEvent T
  have he (j : ℕ) : E ∩ {ω | idx T d ω ≤ j} = A ∩ {ω | T ω ≤ (↑(j / d : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω; cases h : T ω using WithTop.recTopCoe with
    | top =>
      constructor
      · rintro ⟨⟨_, hf⟩, _⟩; exact (hf h).elim
      · rintro ⟨_, hv⟩; change T ω ≤ ↑(j / d : ℝ≥0) at hv
        rw [h] at hv; exact (not_le_of_gt (WithTop.coe_lt_top _) hv).elim
    | coe u =>
      simp only [E, finiteEvent, idx, mem_inter_iff, mem_ofPred_eq, h, Nat.ceil_le,
        WithTop.coe_le_coe, le_div_iff₀ hd]
      have hf : (u : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      change (ω ∈ A ∧ (u : WithTop ℝ≥0) ≠ ⊤) ∧ u * d ≤ ↑j ↔ _
      tauto
  have hcut (j : ℕ) : MeasurableSet[ℱ (j / d)] (E ∩ {ω | idx T d ω ≤ j}) := he j ▸ hA.2 _
  cases k with
  | zero => simpa [cell, E] using hcut 0
  | succ k =>
    have hle : (k : ℝ≥0) / d ≤ (k.succ : ℝ≥0) / d := by gcongr; exact_mod_cast k.le_succ
    convert (hcut (k + 1)).diff (ℱ.mono hle _ (hcut k)) using 1
    ext ω
    change (ω ∈ E ∧ idx T d ω = k + 1) ↔ (ω ∈ E ∧ idx T d ω ≤ k + 1) ∧ ¬ (ω ∈ E ∧ idx T d ω ≤ k)
    by_cases ha : ω ∈ E <;> simp [ha]; omega

private lemma grid_law (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime (past B hm) T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A) (I : Finset ℝ≥0) {d : ℝ≥0}
    (hd : 0 < d) :
    let E := A ∩ finiteEvent T
    let r (ω : Ω) : ℝ≥0 := idx T d ω / d
    (P.restrict E).map (I.restrict ∘ future B r) = P E • BrownianReal.projectiveFamily I := by
  intro E r
  let C := cell A T d
  have hC (k : ℕ) : MeasurableSet[past B hm (k / d)] (C k) := cell_meas hT hA hd k
  have hCm (k) : MeasurableSet (C k) := (past B hm).le _ _ (hC k)
  have hU : ⋃ k, C k = E := by ext ω; simp [C, cell, E]
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij; exact Set.disjoint_left.2 fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)
  have hk : Measurable (idx T d) :=
    Nat.ceil_mono.measurable.comp (hT.measurable'.untopA.mul_const d)
  have hr : Measurable r := (measurable_of_countable (f := fun k : ℕ ↦ (k : ℝ≥0) / d)).comp hk
  let Y := I.restrict ∘ future B r
  have hY : Measurable Y := I.measurable_restrict.comp (future_meas hm hc hr)
  apply Measure.ext; intro V hV
  rw [Measure.map_apply hY hV, ← hU, Measure.restrict_iUnion_apply hdis hCm (hY hV),
    smul_apply, smul_eq_mul, measure_iUnion hdis hCm, ← ENNReal.tsum_mul_right]
  apply tsum_congr; intro k
  let u : ℝ≥0 := k / d
  let D := future B (fun _ ↦ u)
  have hD : Measurable D := future_meas hm hc measurable_const
  have hI : Measurable (I.restrict ∘ D) := I.measurable_restrict.comp hD
  have hsame : Y ⁻¹' V ∩ C k = (I.restrict ∘ D) ⁻¹' V ∩ C k := by
    ext ω; by_cases hw : ω ∈ C k
    · have ht : r ω = u := congrArg (fun j : ℕ ↦ (j : ℝ≥0) / d) hw.2
      have he : Y ω = (I.restrict ∘ D) ω :=
        congrArg (fun v : ℝ≥0 ↦ I.restrict (fun t ↦ B (v + t) ω - B v ω)) ht
      simp only [mem_inter_iff, mem_preimage, he]
    · simp [hw]
  have hi : Indep (MeasurableSpace.comap D inferInstance) (past B hm u) P := by
    rw [Filtration.natural_eq_comap]; exact hB.indepFun_shift u
  have hvD : MeasurableSet[MeasurableSpace.comap D inferInstance] ((I.restrict ∘ D) ⁻¹' V) :=
    (I.measurable_restrict.comp (comap_measurable D)) hV
  have hmass := (Indep_iff _ _ _).1 hi _ _ hvD (hC k)
  rw [Measure.restrict_apply (hY hV), hsame, hmass,
    ← Measure.map_apply hI hV, show P.map (I.restrict ∘ D) = _ from ((hB.shift u).hasLaw I).map_eq,
    mul_comm]

private lemma stopped_law (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime (past B hm) T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A) (I : Finset ℝ≥0) :
    let E := A ∩ finiteEvent T
    (P.restrict E).map (I.restrict ∘ future B (fun ω ↦ (T ω).untopA)) =
      P E • BrownianReal.projectiveFamily I := by
  intro E
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let r (ω : Ω) := (T ω).untopA
  let d (n : ℕ) : ℝ≥0 := 2 ^ n
  let q (n : ℕ) (ω : Ω) : ℝ≥0 := idx T (d n) ω / d n
  let Y := I.restrict ∘ future B r
  let Y' (n : ℕ) := I.restrict ∘ future B (q n)
  have hY : Measurable Y := I.measurable_restrict.comp (future_meas hm hc hT.measurable'.untopA)
  have hYn (n) : Measurable (Y' n) := by
    have hk : Measurable (idx T (d n)) := Nat.ceil_mono.measurable.comp
      (hT.measurable'.untopA.mul_const _)
    exact I.measurable_restrict.comp (future_meas hm hc ((measurable_of_countable
      (f := fun k : ℕ ↦ (k : ℝ≥0) / d n)).comp hk))
  have ht (ω) : Tendsto (fun n ↦ q n ω) atTop (𝓝 (r ω)) := by
    apply NNReal.tendsto_coe.mp
    exact (tendsto_nat_ceil_mul_div_atTop (r ω).2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  have hlim (ω) : Tendsto (fun n ↦ Y' n ω) atTop (𝓝 (Y ω)) := by
    apply tendsto_pi_nhds.2; intro t
    exact ((hc ω).continuousAt.tendsto.comp ((ht ω).add_const (t : ℝ≥0))).sub
      ((hc ω).continuousAt.tendsto.comp (ht ω))
  have hLaw (n) : (P.restrict E).map (Y' n) = P E • BrownianReal.projectiveFamily I :=
    grid_law hB hm hc hT hA I (pow_pos two_pos n)
  have : IsFiniteMeasure (P E • BrownianReal.projectiveFamily I) :=
    hLaw 0 ▸ inferInstanceAs (IsFiniteMeasure ((P.restrict E).map (Y' 0)))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hY.aemeasurable f.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hYn n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ (fun ω ↦ f.norm_coe_le_norm (Y' n ω)))
    (ae_of_all _ (fun ω ↦ f.continuous.continuousAt.tendsto.comp (hlim ω))))
  apply tendsto_const_nhds.congr; intro n
  rw [← hLaw n, integral_map (hYn n).aemeasurable f.continuous.aestronglyMeasurable]; rfl

private lemma path_law (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime (past B hm) T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A) :
    let E := A ∩ finiteEvent T
    (P.restrict E).map (future B (fun ω ↦ (T ω).untopA)) = P E • P.map (path B) := by
  intro E
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ν (I : Finset ℝ≥0) := P E • BrownianReal.projectiveFamily I
  have hpath : Measurable (path B) := measurable_pi_iff.2 hm
  have (I : Finset ℝ≥0) : IsFiniteMeasure (ν I) := by
    dsimp [ν]; rw [← show (P.restrict E).map _ = _ from stopped_law hB hm hc hT hA I]
    infer_instance
  apply IsProjectiveLimit.unique (P := ν)
  · intro I
    rw [Measure.map_map I.measurable_restrict (future_meas hm hc hT.measurable'.untopA)]
    exact stopped_law hB hm hc hT hA I
  · intro I
    rw [Measure.map_smul _ I.measurable_restrict.aemeasurable,
      Measure.map_map I.measurable_restrict hpath]
    exact congrArg (P E • ·) (hB.hasLaw I).map_eq

end Restart

/-- **Strong Markov property of Brownian motion.** Let `B` be a Brownian motion with continuous
paths and measurable coordinates, and `T` a stopping time of its natural filtration with
`P(T < ∞) > 0`. Conditionally on `{T < ∞}`, the process `B^{(T)}_t = B_{T + t} - B_T` is a
Brownian motion independent of the σ-algebra `F_T` of events prior to `T`.

Source: J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*,
[Théorème 14.5.1, pp. 230–231](https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/IPPA2.pdf#page=230). -/
public theorem IsBrownianReal.strongMarkov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) {T : Ω → WithTop ℝ≥0}
    (hT : IsStoppingTime (Filtration.natural B fun t ↦ (hBm t).stronglyMeasurable) T)
    (hfin : P {ω | T ω ≠ ⊤} ≠ 0) :
    IsBrownianReal (fun t ω ↦ B ((T ω).untopA + t) ω - B (T ω).untopA ω)
        (P[|{ω | T ω ≠ ⊤}]) ∧
      Indep (MeasurableSpace.comap
          (fun ω (t : ℝ≥0) ↦ B ((T ω).untopA + t) ω - B (T ω).untopA ω) inferInstance)
        hT.measurableSpace (P[|{ω | T ω ≠ ⊤}]) := by
  let S := Restart.finiteEvent T
  let Q := P[|S]
  let Y := Restart.future B (fun ω ↦ (T ω).untopA)
  let ν := P.map (Restart.path B)
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure_of_finite hfin (measure_ne_top P S)
  have hY : Measurable Y := Restart.future_meas hBm hcont hT.measurable'.untopA
  have hpath : Measurable (Restart.path B) := measurable_pi_iff.2 hBm
  have hmA (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
      (Q.restrict A).map Y = Q A • ν := by
    have hm := hT.measurableSpace_le A hA
    rw [show Q.restrict A = (P S)⁻¹ • P.restrict (A ∩ S) by
      dsimp [Q, ProbabilityTheory.cond]; rw [Measure.restrict_smul, Measure.restrict_restrict hm],
      Measure.map_smul _ hY.aemeasurable,
      show (P.restrict (A ∩ S)).map Y = P (A ∩ S) • ν from Restart.path_law hB hBm hcont hT hA,
      smul_smul, show Q A = _ from cond_apply' (s := S) hm P, inter_comm A S]
  have hmap : Q.map Y = ν := by simpa using hmA univ MeasurableSet.univ
  constructor
  · constructor
    · constructor; intro I
      refine ⟨(I.measurable_restrict.comp hY).aemeasurable, ?_⟩
      change Q.map (I.restrict ∘ Y) = _
      rw [← Measure.map_map I.measurable_restrict hY, hmap,
        show ν = P.map (Restart.path B) from rfl,
        Measure.map_map I.measurable_restrict hpath]
      exact (hB.hasLaw I).map_eq
    · exact ae_of_all _ fun ω ↦
        ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  · rw [Indep_iff]; intro U A hU hA
    obtain ⟨V, hV, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
    have he := congrArg (fun ρ : Measure (ℝ≥0 → ℝ) ↦ ρ V) (hmA A hA)
    change (Q.restrict A).map Y V = (Q A • ν) V at he
    rw [Measure.map_apply hY hV, Measure.restrict_apply (hY hV), smul_apply, smul_eq_mul] at he
    change Q (Y ⁻¹' V ∩ A) = Q (Y ⁻¹' V) * Q A
    rw [he, ← Measure.map_apply hY hV, hmap, mul_comm]

end MathlibExt.Probability.BrownianStrongMarkovWanted
