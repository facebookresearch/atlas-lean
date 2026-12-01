/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The signed coordinate steps, displacement, and row, environment, and path conventions
adapt the definitions below. The IID row law follows the same product measure construction.
The ellipticity predicates use the same lower-bound conditions with the full environment law.
The directional escape predicate adapts the corresponding pathwise limit.

* `DirectionalWalk.lean`, lines 10–32 and 82–83:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalWalk.lean#L10-L32
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalWalk.lean#L82-L83
* `DirectionalBallisticity.lean`, lines 10–25:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalBallisticity.lean#L10-L25
* `VelocityHemisphere.lean`, lines 10–25:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VelocityHemisphere.lean#L10-L25

Published by the OpenAI `openai/math` project under the Apache License, Version 2.0.
The source history records the author as Anonymous; the files carry no separate copyright notice.
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.MarkovChainConstruction

/-!
# IID nearest-neighbor walks in random environments

An environment assigns a normalized row of weights on the signed coordinate steps to each
lattice site. The quenched law uses the same environment throughout a trajectory. The annealed
law averages these quenched laws over the product measure of IID rows.

## Source definitions

* [DirectionalWalk, lines 12–92](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalWalk.lean#L12-L92)
* [DirectionalBallisticity, lines 10–85](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectionalBallisticity.lean#L10-L85)
* [VelocityHemisphere, lines 10–83](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/VelocityHemisphere.lean#L10-L83)
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators ProbabilityTheory

namespace MathlibExt.Probability.NearestNeighborEnvironment

open MarkovChainConstruction

/-- Sites of the integer lattice in dimension `d`, with their product measurable space. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A signed coordinate step: the Boolean is `true` for the positive step. -/
abbrev Step (d : ℕ) := Fin d × Bool

/-- The lattice displacement of a signed coordinate step. -/
def displacement {d : ℕ} (e : Step d) : Site d :=
  fun i ↦ if i = e.1 then (if e.2 then 1 else -1) else 0

/-- The displacement in coordinate `i` is the step's sign at its coordinate and zero elsewhere. -/
lemma displacement_apply {d : ℕ} (e : Step d) (i : Fin d) :
    displacement e i = if i = e.1 then (if e.2 then 1 else -1) else 0 := by
  unfold displacement
  rfl

/-- A row of nonnegative step weights summing to one, with the induced measurable space.
Normalization in `ℝ≥0∞` also rules out infinite entries. -/
abbrev Row (d : ℕ) := {p : Step d → ℝ≥0∞ // ∑ e, p e = 1}

/-- There are no normalized rows on the empty set of steps in dimension zero. -/
instance : IsEmpty (Row 0) := ⟨fun p ↦ by simpa using p.property⟩

/-- An environment gives one row of transition probabilities at each lattice site. -/
abbrev Environment (d : ℕ) := Site d → Row d

/-- Position paths indexed by time, including time zero. -/
abbrev Path (d : ℕ) := ℕ → Site d

variable {d : ℕ}

/-- An individual weight in a normalized row is at most one. -/
lemma weight_le_one (p : Row d) (e : Step d) : p.val e ≤ 1 := by
  calc
    p.val e ≤ ∑ f, p.val f := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ e)
    _ = 1 := p.property

/-- The weight of a particular step is a measurable function of the row. -/
lemma measurable_weight (e : Step d) : Measurable (fun p : Row d ↦ p.val e) :=
  (measurable_pi_apply e).comp measurable_subtype_coe

/-- The law of the environment, with an independent row of law `ν` at each lattice site. -/
noncomputable def iidLaw (ν : Measure (Row d)) [IsProbabilityMeasure ν] :
    Measure (Environment d) :=
  Measure.infinitePi fun _ : Site d ↦ ν

instance (ν : Measure (Row d)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidLaw ν) := by
  unfold iidLaw
  infer_instance

/-- The row at any chosen site has the common row law. -/
lemma iidLaw_map_eval (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x : Site d) :
    (iidLaw ν).map (fun ω ↦ ω x) = ν := Measure.infinitePi_map_eval _ x

/-- Finite cylinder probabilities for the environment are products of the row probabilities. -/
lemma iidLaw_pi (ν : Measure (Row d)) [IsProbabilityMeasure ν] {s : Finset (Site d)}
    {t : Site d → Set (Row d)} (ht : ∀ x ∈ s, MeasurableSet (t x)) :
    iidLaw ν ((↑s : Set (Site d)).pi t) = ∏ x ∈ s, ν (t x) :=
  Measure.infinitePi_pi _ ht

private noncomputable def stepKernel {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype ι] (w : α → ι → ℝ≥0∞) (f : α → ι → β)
    (hw : ∀ i, Measurable (fun a ↦ w a i)) (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    Kernel α β where
  toFun a := Measure.sum fun i ↦ w a i • Measure.dirac (f a i)
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simpa only [Measure.sum_apply _ hs, tsum_fintype, smul_apply,
      Measure.dirac_apply' _ hs, smul_eq_mul, Pi.one_def, Pi.mul_apply, Function.comp_apply] using
      Finset.measurable_sum Finset.univ fun i _ ↦
        (hw i).mul ((measurable_const.indicator hs).comp (hf i) :
          Measurable (fun a ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f a i)))

private lemma stepKernel_apply {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] (w : α → ι → ℝ≥0∞) (f : α → ι → β)
    (hw : ∀ i, Measurable (fun a ↦ w a i)) (hf : ∀ i, Measurable (fun a ↦ f a i))
    (a : α) {s : Set β} (hs : MeasurableSet s) :
    stepKernel w f hw hf a s = ∑ i, w a i * s.indicator 1 (f a i) := by
  simp only [stepKernel, Kernel.coe_mk, Measure.sum_apply _ hs, tsum_fintype,
    smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

private lemma stepKernel_isMarkov {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] (w : α → ι → ℝ≥0∞) (f : α → ι → β)
    (hw : ∀ i, Measurable (fun a ↦ w a i)) (hf : ∀ i, Measurable (fun a ↦ f a i))
    (h : ∀ a, ∑ i, w a i = 1) : IsMarkovKernel (stepKernel w f hw hf) :=
  ⟨fun a ↦ ⟨by rw [stepKernel_apply _ _ _ _ _ MeasurableSet.univ]; simpa using h a⟩⟩

/-- The one-step transition for fixed environment `ω`: at `x`, choose a signed step with the
weights of `ω x`, then add its displacement to `x`. -/
noncomputable def transition (ω : Environment d) : Kernel (Site d) (Site d) :=
  stepKernel (fun x e ↦ (ω x).val e) (fun x e ↦ x + displacement e)
    (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)

instance (ω : Environment d) : IsMarkovKernel (transition ω) :=
  stepKernel_isMarkov _ _ _ _ fun x ↦ (ω x).property

/-- The transition probability of `s` is the sum of the weights of the steps that land in `s`. -/
lemma transition_apply (ω : Environment d) (x : Site d) {s : Set (Site d)}
    (hs : MeasurableSet s) :
    transition ω x s = ∑ e, (ω x).val e * s.indicator 1 (x + displacement e) :=
  stepKernel_apply _ _ _ _ _ hs

private noncomputable def jointTransition (d : ℕ) :
    Kernel (Environment d × Site d) (Environment d × Site d) :=
  stepKernel (fun p e ↦ (p.1 p.2).val e) (fun p e ↦ (p.1, p.2 + displacement e))
    (fun e ↦ measurable_from_prod_countable_left fun x ↦
      (measurable_weight e).comp (measurable_pi_apply x))
    (fun e ↦ measurable_fst.prodMk
      ((Measurable.of_discrete (f := fun x : Site d ↦ x + displacement e)).comp measurable_snd))

private instance : IsMarkovKernel (jointTransition d) :=
  stepKernel_isMarkov _ _ _ _ fun p ↦ (p.1 p.2).property

private def positions (p : ℕ → Environment d × Site d) : Path d := fun n ↦ (p n).2

private lemma measurable_positions : Measurable (positions (d := d)) :=
  Measurable.of_eval fun n ↦ measurable_snd.comp (measurable_pi_apply n)

/-- At a given starting site, the Markov kernel taking an environment to the law on position
paths. The augmented chain carries the input environment unchanged at every transition. -/
noncomputable def quenchedKernel (x : Site d) : Kernel (Environment d) (Path d) :=
  ((Kernel.traj (markovLiftKernel (jointTransition d)) 0).map positions).comap
    (fun ω ↦ fun _ ↦ (ω, x)) (Measurable.of_eval fun _ ↦ measurable_id.prodMk measurable_const)

instance (x : Site d) : IsMarkovKernel (quenchedKernel x) := by
  unfold quenchedKernel
  have := Kernel.IsMarkovKernel.map
    (Kernel.traj (markovLiftKernel (jointTransition d)) 0) measurable_positions
  infer_instance

/-- The quenched path law from `x` in the given environment `ω`. Take `x = 0` to start at the
origin. -/
noncomputable def quenchedLaw (ω : Environment d) (x : Site d) : Measure (Path d) :=
  quenchedKernel x ω

instance (ω : Environment d) (x : Site d) : IsProbabilityMeasure (quenchedLaw ω x) := by
  unfold quenchedLaw
  infer_instance

/-- Evaluating the conditional path kernel gives the quenched law in that environment. -/
lemma quenchedKernel_apply (x : Site d) (ω : Environment d) :
    quenchedKernel x ω = quenchedLaw ω x := by
  unfold quenchedLaw
  rfl

private lemma quenchedLaw_eq_map_traj (ω : Environment d) (x : Site d) :
    quenchedLaw ω x =
      (Kernel.traj (markovLiftKernel (jointTransition d)) 0 (fun _ ↦ (ω, x))).map positions := by
  rw [← quenchedKernel_apply, quenchedKernel, Kernel.comap_apply,
    Kernel.map_apply _ measurable_positions]

private lemma jointTransition_apply (ω : Environment d) (x : Site d) :
    jointTransition d (ω, x) = (transition ω x).map (Prod.mk ω) := by
  ext s hs
  have hm : Measurable (Prod.mk ω : Site d → Environment d × Site d) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hs, transition_apply _ _ (hm hs), jointTransition,
    stepKernel_apply _ _ _ _ _ hs]
  rfl

private abbrev History (S : Type*) (n : ℕ) := ↥(Finset.Iic n) → S

private def withEnvironment (ω : Environment d) {n : ℕ} (h : History (Site d) n) :
    History (Environment d × Site d) n := fun i ↦ (ω, h i)

private lemma measurable_withEnvironment (ω : Environment d) (n : ℕ) :
    Measurable (withEnvironment ω (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_const.prodMk (measurable_pi_apply i)

private def appendSite {S : Type*} [MeasurableSpace S] (n : ℕ) (h : History S n) (y : S) :
    History S (n + 1) :=
  IicProdIoc (X := fun _ ↦ S) n (n + 1)
    (h, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S) n y)

private lemma measurable_appendSite {S : Type*} [MeasurableSpace S] (n : ℕ) (h : History S n) :
    Measurable (appendSite n h) :=
  measurable_IicProdIoc.comp
    (measurable_const.prodMk (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S) n).measurable)

private lemma withEnvironment_appendSite (ω : Environment d) (n : ℕ)
    (h : History (Site d) n) (y : Site d) :
    withEnvironment ω (appendSite n h y) = appendSite n (withEnvironment ω h) (ω, y) := by
  funext i
  by_cases hi : i.val ≤ n
  · simp [withEnvironment, appendSite, IicProdIoc, hi]
  · simp [withEnvironment, appendSite, IicProdIoc, hi, MeasurableEquiv.piSingleton]

private lemma partialTraj_appendSite {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (n : ℕ) (h : History S n) :
    Kernel.partialTraj (X := fun _ ↦ S) (markovLiftKernel κ) n (n + 1) h =
      ((markovLiftKernel κ n) h).map (appendSite n h) := by
  ext s hs
  have hm : Measurable (IicProdIoc (X := fun _ ↦ S) n (n + 1)) := measurable_IicProdIoc
  have hp : Measurable (Prod.mk h : (↥(Finset.Ioc n (n + 1)) → S) → _) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ hm _ hs,
    Kernel.id_prod_apply' _ _ (hm hs),
    Kernel.map_apply' _ (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S) n).measurable _
      (hp (hm hs)),
    Measure.map_apply (measurable_appendSite n h) hs]
  rfl

private abbrev State (d : ℕ) := Environment d × Site d

private noncomputable abbrev jointLift (d : ℕ) := markovLiftKernel (jointTransition d)

private noncomputable abbrev siteLift (ω : Environment d) := markovLiftKernel (transition ω)

private lemma nextHistory_withEnvironment (ω : Environment d) (n : ℕ) (h : History (Site d) n) :
    Kernel.partialTraj (X := fun _ ↦ State d) (jointLift d) n (n + 1) (withEnvironment ω h) =
      (Kernel.partialTraj (X := fun _ ↦ Site d) (siteLift ω) n (n + 1) h).map
        (withEnvironment ω) := by
  rw [partialTraj_appendSite, partialTraj_appendSite, Measure.map_map
    (measurable_withEnvironment ω (n + 1)) (measurable_appendSite n h)]
  simp only [markovLiftKernel, Kernel.comap_apply, withEnvironment, jointTransition_apply]
  have hm : Measurable (Prod.mk ω : Site d → State d) := measurable_const.prodMk measurable_id
  rw [Measure.map_map (measurable_appendSite n (withEnvironment ω h)) hm]
  congr 1
  exact funext (fun y ↦ (withEnvironment_appendSite ω n h y).symm)

private lemma partialTraj_withEnvironment (ω : Environment d) (n : ℕ) (h : History (Site d) 0) :
    Kernel.partialTraj (X := fun _ ↦ State d) (jointLift d) 0 n (withEnvironment ω h) =
      (Kernel.partialTraj (X := fun _ ↦ Site d) (siteLift ω) 0 n h).map (withEnvironment ω) := by
  induction n with
  | zero => rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply,
      Kernel.id_apply, Measure.map_dirac]
  | succ n ih =>
    ext s hs
    rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n), Kernel.comp_apply' _ _ _ hs, ih,
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_withEnvironment ω n),
      Measure.map_apply (measurable_withEnvironment ω (n + 1)) hs,
      Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
      Kernel.comp_apply' _ _ _ (measurable_withEnvironment ω (n + 1) hs)]
    congr 1
    funext g
    rw [nextHistory_withEnvironment, Measure.map_apply (measurable_withEnvironment ω (n + 1)) hs]

private def historyPositions {n : ℕ} (h : History (State d) n) : History (Site d) n :=
  fun i ↦ (h i).2

private lemma measurable_historyPositions (n : ℕ) :
    Measurable (historyPositions (d := d) (n := n)) :=
  Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)

private lemma projectedTraj_eq_traj (ω : Environment d) :
    ((Kernel.traj (jointLift d) 0).map positions).comap
        (withEnvironment ω) (measurable_withEnvironment ω 0) =
      Kernel.traj (X := fun _ ↦ Site d) (siteLift ω) 0 := by
  apply Kernel.eq_traj (X := fun _ ↦ Site d) (siteLift ω)
  intro n
  ext h : 1
  rw [Kernel.map_apply _ (Preorder.measurable_frestrictLe n), Kernel.comap_apply,
    Kernel.map_apply _ measurable_positions,
    Measure.map_map (Preorder.measurable_frestrictLe n) measurable_positions]
  have hR : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ State d) n) :=
    Preorder.measurable_frestrictLe n
  change Measure.map (historyPositions ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ State d) n) _ = _
  rw [← Measure.map_map (measurable_historyPositions n) hR,
    Kernel.traj_map_frestrictLe_apply, partialTraj_withEnvironment,
    Measure.map_map (measurable_historyPositions n) (measurable_withEnvironment ω n)]
  change Measure.map id _ = _
  rw [Measure.map_id]

private lemma trajMeasure_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    markovChainMeasure κ (Measure.dirac x) =
      Kernel.traj (X := fun _ ↦ S) (markovLiftKernel κ) 0 (fun _ ↦ x) := by
  rw [markovChainMeasure, Kernel.trajMeasure, Measure.map_dirac]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.traj _ _).aemeasurable, lintegral_dirac]
  rfl

/-- The environment-measurable construction agrees with the canonical Markov chain for the
fixed transition `transition ω` and initial distribution concentrated at `x`. -/
lemma quenchedLaw_eq_markovChainMeasure (ω : Environment d) (x : Site d) :
    quenchedLaw ω x = markovChainMeasure (transition ω) (Measure.dirac x) := by
  have h := congrArg (fun k : Kernel (History (Site d) 0) (Path d) ↦ k (fun _ ↦ x))
    (projectedTraj_eq_traj ω)
  change ((Kernel.traj (jointLift d) 0).map positions).comap
      (withEnvironment ω) (measurable_withEnvironment ω 0) (fun _ ↦ x) = _ at h
  rw [Kernel.comap_apply, Kernel.map_apply _ measurable_positions] at h
  change (Kernel.traj (jointLift d) 0 (fun _ ↦ (ω, x))).map positions = _ at h
  rw [quenchedLaw_eq_map_traj, h, trajMeasure_dirac]

/-- The quenched path starts at its designated site with probability one. -/
lemma quenchedLaw_map_zero (ω : Environment d) (x : Site d) :
    (quenchedLaw ω x).map (fun p ↦ p 0) = Measure.dirac x := by
  rw [quenchedLaw_eq_markovChainMeasure, markovChainMeasure_initial_distribution]

private lemma appendSite_eq_prefix_iff (n : ℕ) (p : Path d) (h : History (Site d) n)
    (y : Site d) :
    appendSite n h y = Preorder.frestrictLe n.succ p ↔
      h = Preorder.frestrictLe n p ∧ y = p n.succ := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · funext i
      have hi := Finset.mem_Iic.mp i.property
      have hle : i.val ≤ n.succ := hi.trans (Nat.le_succ n)
      simpa [appendSite, IicProdIoc, hi, Preorder.frestrictLe] using
        congrFun he ⟨i.val, Finset.mem_Iic.mpr hle⟩
    · simpa [appendSite, IicProdIoc, Preorder.frestrictLe, MeasurableEquiv.piSingleton] using
        congrFun he ⟨n.succ, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases hi : i.val ≤ n
    · simp [appendSite, IicProdIoc, hi, Preorder.frestrictLe]
    · have he : i.val = n.succ :=
        Nat.le_antisymm (Finset.mem_Iic.mp i.property) (Nat.succ_le_of_lt (lt_of_not_ge hi))
      simp [appendSite, IicProdIoc, he, Preorder.frestrictLe, MeasurableEquiv.piSingleton]

private lemma partialTraj_prefix_succ (ω : Environment d) (x : Site d)
    (n : ℕ) (p : Path d) :
    Kernel.partialTraj (X := fun _ ↦ Site d) (siteLift ω) 0 n.succ (fun _ ↦ x)
        {Preorder.frestrictLe n.succ p} =
      Kernel.partialTraj (X := fun _ ↦ Site d) (siteLift ω) 0 n (fun _ ↦ x)
        {Preorder.frestrictLe n p} * transition ω (p n) {p n.succ} := by
  classical
  rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
    Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
  have h (g : History (Site d) n) :
      Kernel.partialTraj (X := fun _ ↦ Site d) (siteLift ω) n n.succ g
          {Preorder.frestrictLe n.succ p} =
        ({Preorder.frestrictLe n p} : Set (History (Site d) n)).indicator
          (fun _ ↦ transition ω (p n) {p n.succ}) g := by
    rw [partialTraj_appendSite, Measure.map_apply (measurable_appendSite n g)
      (measurableSet_singleton _)]
    by_cases hg : g = Preorder.frestrictLe n p
    · have hs : appendSite n g ⁻¹' ({Preorder.frestrictLe n.succ p} : Set _) = {p n.succ} := by
        ext y
        simp [appendSite_eq_prefix_iff, hg]
      rw [hs, hg, Set.indicator_of_mem (by simp), markovLiftKernel, Kernel.comap_apply]
      rfl
    · have hs : appendSite n g ⁻¹' ({Preorder.frestrictLe n.succ p} : Set _) = ∅ := by
        ext y
        simp [appendSite_eq_prefix_iff, hg]
      rw [hs, measure_empty, Set.indicator_of_notMem (by simpa using hg)]
  simp_rw [h]
  rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const, mul_comm]

private lemma prefix_eq_preimage (n : ℕ) (p : Path d) :
    {q : Path d | ∀ k ≤ n, q k = p k} =
      Preorder.frestrictLe (π := fun _ : ℕ ↦ Site d) n ⁻¹'
        {Preorder.frestrictLe n p} := by
  ext q
  change (∀ k ≤ n, q k = p k) ↔ Preorder.frestrictLe n q = Preorder.frestrictLe n p
  exact ⟨fun h ↦ funext (fun i ↦ h i.val (Finset.mem_Iic.mp i.property)),
    fun h k hk ↦ congrFun h ⟨k, Finset.mem_Iic.mpr hk⟩⟩

/-- Requiring a path to agree with a specified prefix defines a measurable event. -/
lemma measurableSet_prefix (n : ℕ) (p : Path d) :
    MeasurableSet {q : Path d | ∀ k ≤ n, q k = p k} := by
  rw [prefix_eq_preimage n p]
  exact Preorder.measurable_frestrictLe n (measurableSet_singleton _)

/-- The probability of a specified finite position prefix is its starting-site indicator
multiplied by the transition probabilities along that prefix. Each repeated site in the
product uses the row of the same environment. -/
lemma quenchedLaw_prefix (ω : Environment d) (x : Site d) (n : ℕ) (p : Path d) :
    quenchedLaw ω x {q | ∀ k ≤ n, q k = p k} =
      ({x} : Set (Site d)).indicator 1 (p 0) *
        ∏ k ∈ Finset.range n, transition ω (p k) {p (k + 1)} := by
  rw [prefix_eq_preimage n p,
    ← Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton _),
    quenchedLaw_eq_markovChainMeasure, trajMeasure_dirac, Kernel.traj_map_frestrictLe_apply]
  induction n with
  | zero =>
    have h : (fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ x) = Preorder.frestrictLe 0 p ↔ p 0 = x := by
      constructor
      · intro heq
        exact (congrFun heq ⟨0, Finset.mem_Iic.mpr le_rfl⟩).symm
      · intro heq
        funext i
        have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
        simpa [Preorder.frestrictLe, hi] using heq.symm
    classical
    rw [Kernel.partialTraj_self, Kernel.id_apply, Measure.dirac_apply', Finset.prod_range_zero,
      mul_one]
    · by_cases hx : p 0 = x <;> simp [Set.indicator, h, hx]
    · exact measurableSet_singleton _
  | succ n ih => rw [partialTraj_prefix_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- The quenched law depends measurably on the environment, at every fixed starting site. -/
lemma measurable_quenchedLaw (x : Site d) : Measurable (fun ω ↦ quenchedLaw ω x) :=
  (quenchedKernel x).measurable

/-- The annealed law from `x`: integrate the conditional path law against the IID environment
law. The environment is drawn only once, including for paths that revisit a site. -/
noncomputable def annealedLaw (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x : Site d) :
    Measure (Path d) :=
  quenchedKernel x ∘ₘ iidLaw ν

instance (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x : Site d) :
    IsProbabilityMeasure (annealedLaw ν x) := by
  unfold annealedLaw
  infer_instance

/-- On a measurable event the annealed probability integrates the quenched probability
against the IID law of the single environment. -/
lemma annealedLaw_apply (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x : Site d)
    {s : Set (Path d)} (hs : MeasurableSet s) :
    annealedLaw ν x s = ∫⁻ ω, quenchedLaw ω x s ∂iidLaw ν := by
  rw [annealedLaw, Measure.bind_apply hs (quenchedKernel x).aemeasurable]
  simp only [quenchedKernel_apply]

/-- Sampling the environment does not change the fixed starting position. -/
lemma annealedLaw_map_zero (ν : Measure (Row d)) [IsProbabilityMeasure ν] (x : Site d) :
    (annealedLaw ν x).map (fun p ↦ p 0) = Measure.dirac x := by
  ext s hs
  have h := measurable_pi_apply (X := fun _ : ℕ ↦ Site d) 0
  rw [Measure.map_apply h hs, annealedLaw_apply _ _ (h hs)]
  simp_rw [← Measure.map_apply h hs, quenchedLaw_map_zero]
  simp

/-- Strict ellipticity: for almost every environment all signed steps have strictly positive
weight at every site. -/
def StrictlyElliptic (μ : Measure (Environment d)) : Prop :=
  ∀ᵐ ω ∂μ, ∀ (x : Site d) (e : Step d), 0 < (ω x).val e

/-- Uniform ellipticity: one deterministic positive bound works for all sites and steps in
almost every environment. -/
def UniformlyElliptic (μ : Measure (Environment d)) : Prop :=
  ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᵐ ω ∂μ, ∀ (x : Site d) (e : Step d), κ ≤ (ω x).val e

/-- The characterization of strict ellipticity as an almost-sure statement on the environment. -/
lemma strictlyElliptic_iff (μ : Measure (Environment d)) :
    StrictlyElliptic μ ↔ ∀ᵐ ω ∂μ, ∀ (x : Site d) (e : Step d), 0 < (ω x).val e := Iff.rfl

/-- Uniform ellipticity places the positive lower bound outside the almost-sure quantifier. -/
lemma uniformlyElliptic_iff (μ : Measure (Environment d)) :
    UniformlyElliptic μ ↔
      ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᵐ ω ∂μ, ∀ (x : Site d) (e : Step d), κ ≤ (ω x).val e := Iff.rfl

/-- A deterministic positive lower bound implies almost-sure positivity of every step. -/
lemma UniformlyElliptic.strictlyElliptic {μ : Measure (Environment d)}
    (h : UniformlyElliptic μ) : StrictlyElliptic μ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact h.mono fun _ hω x e ↦ hκ.trans_le (hω x e)

/-- Directional escape: the real dot product of the position and `ℓ` tends to `+∞`. -/
def EscapesInDirection (ℓ : Fin d → ℝ) (p : Path d) : Prop :=
  Tendsto (fun n ↦ ∑ i, (p n i : ℝ) * ℓ i) atTop atTop

/-- Directional escape is convergence of the dot products to `atTop`. -/
lemma escapesInDirection_iff (ℓ : Fin d → ℝ) (p : Path d) :
    EscapesInDirection ℓ p ↔ Tendsto (fun n ↦ ∑ i, (p n i : ℝ) * ℓ i) atTop atTop := Iff.rfl

/-- Directional escape is a measurable path event. -/
lemma measurableSet_escapesInDirection (ℓ : Fin d → ℝ) :
    MeasurableSet {p : Path d | EscapesInDirection ℓ p} := by
  unfold EscapesInDirection
  exact measurableSet_tendsto atTop fun n ↦
    (Measurable.of_discrete (f := fun x : Site d ↦ ∑ i, (x i : ℝ) * ℓ i)).comp
      (measurable_pi_apply n)

end MathlibExt.Probability.NearestNeighborEnvironment
