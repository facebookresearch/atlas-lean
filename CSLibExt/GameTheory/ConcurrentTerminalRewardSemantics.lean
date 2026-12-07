/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.ConcurrentTerminalReward
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Probability semantics of concurrent terminal-reward games

For a terminal-reward game on finite types of states, players and actions, with measurable
singletons on states, this module constructs the probability semantics (`Semantics`) that
`CSLibExt.GameTheory.ConcurrentTerminalReward` specifies. A strategy profile gives, at each time
`n`, a kernel from the states at times `0, …, n` to the state at time `n + 1`: the distribution
`nextProbability` of the next state after the history of those states. The law of the runs from an
initial state is the Ionescu–Tulcea trajectory measure of these kernels started from the point
mass at that state (`ProbabilityTheory.Kernel.trajMeasure`). Its value on the set of sequences
that agree with a given one at times `0, …, n` is that sequence's prefix probability, by
induction on `n`. A probability measure with these values has the same laws at every finite set
of times, so it is this law: both are projective limits of that family of laws. The law gives
full mass to realizable runs, as no mass goes to a state that no joint action reaches. The
terminal reward of a state sequence, the reward of the first final state it visits and zero if it
visits none, is measurable and takes finitely many values, so it is integrable under every finite
measure.

## Main definitions

* `Cslib.ConcurrentTerminalRewardGamesWanted.concurrent_terminal_reward_game_wanted`: the
  probability semantics of a terminal-reward game on finite states, players and actions.

## References

* Patricia Bouyer, Nicolas Markey and Daniel Stan, "Stochastic Equilibria under Imprecise
  Deviations in Terminal-Reward Concurrent Games", EPTCS 226 (2016), 61–75, numbering of
  arXiv:1609.04089v1 (the version read): Section 2.2, p. 64. They define the probability measure
  that a strategy profile induces on runs by its values on cylinders: the cylinder of a history
  `s₁ ⋯ sₚ` has the product over `i` of the probability of `sᵢ` after the prefix `s₁ ⋯ sᵢ₋₁`, and
  the measure extends in a unique way to the σ-algebra that the cylinders generate.
-/

public section

namespace Cslib.GameTheory.ConcurrentTerminalReward

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

variable {S I A : Type*}

section OneStep

variable [Fintype S] [Fintype I] [Fintype A]

-- For finite states, players and actions, the probabilities of the next state sum to one.
private lemma sum_nextProbability (g : Arena S I A) (σ : ∀ i, Strategy g i) (h : StateHistory S) :
    ∑ t, nextProbability g σ h t = 1 := by
  classical
  simp only [nextProbability]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hpmf (a : I → A) : ∑ t, g.tab (h.val.getLast h.property) a t = 1 := by
    simpa [tsum_fintype] using PMF.tsum_coe (g.tab (h.val.getLast h.property) a)
  simp_rw [hpmf, mul_one]
  rw [← Fintype.prod_sum (fun i x => (σ i).val h x)]
  refine Finset.prod_eq_one fun i _ => ?_
  simpa [tsum_fintype] using PMF.tsum_coe ((σ i).val h)

-- For finite states, players and actions, the distribution of the next state after a history.
private noncomputable def nextPMF (g : Arena S I A) (σ : ∀ i, Strategy g i) (h : StateHistory S) :
    PMF S :=
  PMF.ofFintype (nextProbability g σ h) (sum_nextProbability g σ h)

omit [Fintype S] in
-- For finite players and actions, no mass goes to a state that no joint action reaches from the
-- last state of the history.
private lemma nextProbability_eq_zero (g : Arena S I A) (σ : ∀ i, Strategy g i)
    (h : StateHistory S) {t : S} (ht : ¬ g.Step (h.val.getLast h.property) t) :
    nextProbability g σ h t = 0 := by
  classical
  simp only [nextProbability]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : g.tab (h.val.getLast h.property) a t = 0 :=
    (PMF.apply_eq_zero_iff _ _).2 fun hmem => ht ⟨a, hmem⟩
  rw [this, mul_zero]

end OneStep

section Histories

-- A state sequence extending a state assignment on the times `0, …, n`.
private def extendIic (n : ℕ) (x : ↥(Iic n) → S) : ℕ → S :=
  fun i => if h : i ≤ n then x ⟨i, mem_Iic.2 h⟩ else x ⟨n, mem_Iic.2 le_rfl⟩

private lemma frestrictLe_extendIic (n : ℕ) (x : ↥(Iic n) → S) :
    frestrictLe n (extendIic n x) = x := by
  funext i
  simp [frestrictLe, Finset.restrict, extendIic, mem_Iic.1 i.2]

private lemma statePrefix_congr {r r' : ℕ → S} {n : ℕ} (h : ∀ i ≤ n, r i = r' i) :
    statePrefix r n = statePrefix r' n := by
  apply Subtype.ext
  simp only [statePrefix]
  exact List.map_congr_left fun i hi => h i (Nat.lt_succ_iff.1 (List.mem_range.1 hi))

private lemma statePrefix_extendIic (n : ℕ) (r : ℕ → S) :
    statePrefix (extendIic n (frestrictLe n r)) n = statePrefix r n :=
  statePrefix_congr fun i hi => by simp [extendIic, hi, frestrictLe, Finset.restrict]

private lemma getLast_statePrefix (r : ℕ → S) (n : ℕ) :
    (statePrefix r n).val.getLast (statePrefix r n).property = r n := by
  simp [statePrefix]

-- The set of sequences that agree with `r` at times `0, …, n` is the fiber through `r` of the
-- restriction to those times.
private lemma setOf_forall_le_eq (r : ℕ → S) (n : ℕ) :
    {r' : ℕ → S | ∀ t ≤ n, r' t = r t} =
      frestrictLe (π := fun _ => S) n ⁻¹' {frestrictLe n r} := by
  ext r'
  simp [funext_iff, frestrictLe]

end Histories

section Law

variable [Fintype S] [Fintype I] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]

-- For finite states, players and actions, with measurable singletons on states, the one-step
-- kernel: given the states at times `0, …, n`, the distribution of the state at time `n + 1`.
private noncomputable def stepKernel (g : Arena S I A) (σ : ∀ i, Strategy g i) (n : ℕ) :
    Kernel (↥(Iic n) → S) S :=
  Kernel.ofFunOfCountable fun x => (nextPMF g σ (statePrefix (extendIic n x) n)).toMeasure

private instance (g : Arena S I A) (σ : ∀ i, Strategy g i) (n : ℕ) :
    IsMarkovKernel (stepKernel g σ n) :=
  ⟨fun x => by
    change IsProbabilityMeasure (nextPMF g σ (statePrefix (extendIic n x) n)).toMeasure
    infer_instance⟩

private lemma stepKernel_apply_singleton (g : Arena S I A) (σ : ∀ i, Strategy g i) (n : ℕ)
    (r : ℕ → S) (t : S) :
    stepKernel g σ n (frestrictLe n r) {t} = nextProbability g σ (statePrefix r n) t := by
  change (nextPMF g σ (statePrefix (extendIic n (frestrictLe n r)) n)).toMeasure {t} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t), statePrefix_extendIic]
  rfl

-- For finite states, players and actions, with measurable singletons on states, the law of the
-- runs from `s₀`: the Ionescu–Tulcea trajectory measure of the one-step kernels, started from the
-- point mass at `s₀`.
private noncomputable def runLaw (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) :
    Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) (Measure.dirac s₀) (stepKernel g σ)

private instance (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) :
    IsProbabilityMeasure (runLaw g σ s₀) := by
  unfold runLaw; infer_instance

private lemma runLaw_map_zero (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) :
    (runLaw g σ s₀).map (fun r => r 0) = Measure.dirac s₀ := by
  have h_decomp : (fun (f : ℕ → S) => f 0) =
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)) ∘
        (Preorder.frestrictLe 0) := by
    ext ω; rfl
  rw [h_decomp, ← Measure.map_map
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).measurable
    (Preorder.measurable_frestrictLe 0)]
  unfold runLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).measurable
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => S)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private lemma runLaw_compProd (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) (n : ℕ) :
    (runLaw g σ s₀).map (frestrictLe n) ⊗ₘ stepKernel g σ n =
      (runLaw g σ s₀).map (fun x => (frestrictLe n x, x (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S)
    (μ₀ := Measure.dirac s₀) (κ := stepKernel g σ) (a := n)

private lemma runLaw_cylinder (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) (r : ℕ → S)
    (n : ℕ) : runLaw g σ s₀ {r' | ∀ t ≤ n, r' t = r t} = prefixProbability g σ s₀ r n := by
  classical
  induction n with
  | zero =>
    have h : {r' : ℕ → S | ∀ t ≤ 0, r' t = r t} = (fun r' : ℕ → S => r' 0) ⁻¹' {r 0} := by
      ext r'; simp
    rw [h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      runLaw_map_zero, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rcases eq_or_ne (r 0) s₀ with h0 | h0
    · simp [prefixProbability, Set.indicator, h0]
    · simp [prefixProbability, Set.indicator, h0, h0.symm]
  | succ n ih =>
    have hpair : Measurable fun x : ℕ → S => (frestrictLe n x, x (n + 1)) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hnext : {r' : ℕ → S | ∀ t ≤ n + 1, r' t = r t} =
        (fun x : ℕ → S => (frestrictLe n x, x (n + 1))) ⁻¹' ({frestrictLe n r} ×ˢ {r (n + 1)}) := by
      rw [Set.mk_preimage_prod, ← setOf_forall_le_eq]
      ext r'
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · exact fun h => ⟨fun t ht => h t (ht.trans n.le_succ), h (n + 1) le_rfl⟩
      · rintro ⟨h, h'⟩ t ht
        rcases Nat.lt_or_eq_of_le ht with ht | rfl
        · exact h t (Nat.lt_succ_iff.1 ht)
        · exact h'
    rw [hnext, ← Measure.map_apply hpair ((measurableSet_singleton _).prod
        (measurableSet_singleton _)), ← runLaw_compProd, Measure.compProd_apply_prod
        (measurableSet_singleton _) (measurableSet_singleton _), lintegral_singleton,
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      ← setOf_forall_le_eq, ih, stepKernel_apply_singleton]
    simp only [prefixProbability]
    split_ifs <;> simp [Finset.prod_range_succ, mul_comm]

private lemma ae_isRun_runLaw (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S) :
    ∀ᵐ r ∂runLaw g σ s₀, g.IsRun r := by
  suffices h : ∀ n, ∀ᵐ r ∂runLaw g σ s₀, g.Step (r n) (r (n + 1)) from
    (ae_all_iff.2 h).mono fun r hr => hr
  intro n
  have hpair : Measurable fun x : ℕ → S => (frestrictLe n x, x (n + 1)) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hD : MeasurableSet {p : (↥(Iic n) → S) × S | ¬ g.Step (p.1 ⟨n, mem_Iic.2 le_rfl⟩) p.2} :=
    MeasurableSet.of_discrete
  rw [ae_iff]
  change runLaw g σ s₀ ((fun x : ℕ → S => (frestrictLe n x, x (n + 1))) ⁻¹'
    {p : (↥(Iic n) → S) × S | ¬ g.Step (p.1 ⟨n, mem_Iic.2 le_rfl⟩) p.2}) = 0
  rw [← Measure.map_apply hpair hD, ← runLaw_compProd, Measure.compProd_apply hD]
  refine (lintegral_congr fun x => ?_).trans (lintegral_zero)
  change (nextPMF g σ (statePrefix (extendIic n x) n)).toMeasure _ = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  intro t ht htD
  refine ht (nextProbability_eq_zero g σ _ ?_)
  rw [getLast_statePrefix]
  simpa [extendIic] using htD

-- For finite states, players and actions, with measurable singletons on states, a probability
-- measure whose value on the set of sequences that agree with any `r` at times `0, …, n` is the
-- prefix probability of `r` is `runLaw g σ s₀`: both are projective limits of the restrictions of
-- `runLaw g σ s₀` to finite sets of times.
private lemma eq_runLaw (g : Arena S I A) (σ : ∀ i, Strategy g i) (s₀ : S)
    (μ : Measure (ℕ → S)) [IsProbabilityMeasure μ]
    (hμ : ∀ (r : ℕ → S) n, μ {r' | ∀ t ≤ n, r' t = r t} = prefixProbability g σ s₀ r n) :
    μ = runLaw g σ s₀ := by
  have hmap (n : ℕ) : μ.map (frestrictLe n) = (runLaw g σ s₀).map (frestrictLe n) := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      ← frestrictLe_extendIic n x, ← setOf_forall_le_eq, hμ, runLaw_cylinder]
  let P : ∀ J : Finset ℕ, Measure (∀ j : J, (fun _ : ℕ => S) j) :=
    fun J => (runLaw g σ s₀).map J.restrict
  have hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => S) P := fun I J hJI => by
    change (runLaw g σ s₀).map J.restrict = ((runLaw g σ s₀).map I.restrict).map _
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),
      Finset.restrict₂_comp_restrict]
  have : ∀ J, IsFiniteMeasure (P J) := fun J => by
    change IsFiniteMeasure ((runLaw g σ s₀).map J.restrict); infer_instance
  have hlaw : IsProjectiveLimit (runLaw g σ s₀) P := fun _ => rfl
  have hμP : IsProjectiveLimit μ P := (isProjectiveLimit_nat_iff (X := fun _ => S) hP μ).2 hmap
  exact hμP.unique hlaw

end Law

section Rewards

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

-- The reward of a state for a player: the reward of a final state, and zero for any other state.
private noncomputable def stateReward (g : TerminalRewardGame S I A) (i : I) (s : S) : ℝ := by
  classical exact if h : g.arena.IsFinal s then g.reward i ⟨s, h⟩ else 0

-- The first time at which a state sequence visits a final state, and zero if it never does.
private noncomputable def stopTime (g : TerminalRewardGame S I A) (r : ℕ → S) : ℕ := by
  classical exact if h : g.arena.Terminates r then Nat.find h else 0

omit [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma runReward_eq (g : TerminalRewardGame S I A) (i : I) (r : ℕ → S) :
    g.runReward i r = stateReward g i (r (stopTime g r)) := by
  classical
  unfold TerminalRewardGame.runReward stopTime stateReward
  by_cases h : g.arena.Terminates r
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left (Nat.find_spec h)]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right fun h0 => h ⟨0, h0⟩]

private lemma measurable_isFinal (g : TerminalRewardGame S I A) (n : ℕ) :
    Measurable fun r : ℕ → S => g.arena.IsFinal (r n) :=
  (Measurable.of_discrete (f := fun s : S => g.arena.IsFinal s)).comp (measurable_pi_apply n)

omit [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma stopTime_eq_iff (g : TerminalRewardGame S I A) (r : ℕ → S) (n : ℕ) :
    stopTime g r = n ↔ (g.arena.IsFinal (r n) ∧ ∀ m < n, ¬ g.arena.IsFinal (r m)) ∨
      (¬ g.arena.Terminates r ∧ n = 0) := by
  classical
  unfold stopTime
  by_cases h : g.arena.Terminates r
  · rw [dite_eq_left h]
    refine (Nat.find_eq_iff (p := fun n => g.arena.IsFinal (r n)) h).trans ?_
    simp [h]
  · rw [dite_eq_right h]
    have hn : ¬ g.arena.IsFinal (r n) := fun hn => h ⟨n, hn⟩
    simp [hn, h, eq_comm]

private lemma measurable_stopTime (g : TerminalRewardGame S I A) : Measurable (stopTime g) := by
  refine measurable_to_countable' fun n => ?_
  have h : stopTime g ⁻¹' {n} = {r | (g.arena.IsFinal (r n) ∧ ∀ m < n, ¬ g.arena.IsFinal (r m)) ∨
      (¬ g.arena.Terminates r ∧ n = 0)} := by
    ext r
    exact stopTime_eq_iff g r n
  rw [h]
  refine Measurable.setOf (Measurable.or ?_ ?_)
  · exact (measurable_isFinal g n).and
      (Measurable.forall fun m => measurable_const.imp (measurable_isFinal g m).not)
  · exact (Measurable.exists fun m => measurable_isFinal g m).not.and measurable_const

-- For finite states with measurable singletons, the state of a state sequence at its stopping
-- time is a measurable function of the sequence.
private lemma measurable_stopState (g : TerminalRewardGame S I A) :
    Measurable fun r : ℕ → S => r (stopTime g r) := by
  refine measurable_to_countable' fun s => ?_
  have h : (fun r : ℕ → S => r (stopTime g r)) ⁻¹' {s} =
      ⋃ n, (stopTime g ⁻¹' {n} ∩ (fun r : ℕ → S => r n) ⁻¹' {s}) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨stopTime g r, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => ((measurable_stopTime g) (measurableSet_singleton n)).inter
    ((measurable_pi_apply n) (measurableSet_singleton s))

private lemma measurable_runReward (g : TerminalRewardGame S I A) (i : I) :
    Measurable (g.runReward i) := by
  have h : g.runReward i = stateReward g i ∘ fun r => r (stopTime g r) :=
    funext (runReward_eq g i)
  rw [h]
  exact (Measurable.of_discrete (f := stateReward g i)).comp (measurable_stopState g)

private lemma integrable_runReward (g : TerminalRewardGame S I A) (μ : Measure (ℕ → S))
    [IsFiniteMeasure μ] (i : I) : Integrable (g.runReward i) μ := by
  have := Fintype.ofFinite S
  refine Integrable.of_bound (measurable_runReward g i).aestronglyMeasurable
    (∑ s, |stateReward g i s|) (ae_of_all _ fun r => ?_)
  rw [runReward_eq, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun s => |stateReward g i s|) (fun s _ => abs_nonneg _)
    (mem_univ _)

end Rewards

-- Every player has a strategy: at each history, the point mass at an action available at its last
-- state.
private lemma strategy_nonempty (g : Arena S I A) (i : I) : Nonempty (Strategy g i) :=
  ⟨⟨fun h => PMF.pure (g.allow_nonempty i (h.val.getLast h.property)).some, fun h => by
    rw [PMF.support_pure, Set.singleton_subset_iff]
    exact (g.allow_nonempty i _).some_mem⟩⟩

end Cslib.GameTheory.ConcurrentTerminalReward

namespace Cslib.ConcurrentTerminalRewardGamesWanted

open Cslib.GameTheory.ConcurrentTerminalReward

/-- **Probability semantics of concurrent terminal-reward games.** Let g be a terminal-reward
game on finite types of states, players and actions, with the discrete sigma algebra on states.
Then every player has a behavioral strategy (every set of available actions is nonempty, so a
player can play a Dirac distribution on an available action), and each strategy profile and
initial state determine a unique probability measure on runs whose probability of every finite
state prefix is the prefix probability of independent simultaneous randomization. That measure
is concentrated on realizable runs, and under it each player's terminal reward is measurable and
integrable, so the expected payoffs of the strategic game of expected rewards are well defined.

Source: Patricia Bouyer, Nicolas Markey and Daniel Stan, "Stochastic Equilibria under
Imprecise Deviations in Terminal-Reward Concurrent Games", EPTCS 226 (2016), 61–75,
doi:10.4204/EPTCS.226.5, arXiv:1609.04089v1, Section 2, Definitions 1–4. -/
noncomputable def concurrent_terminal_reward_game_wanted {S I A : Type*}
    [Fintype S] [Fintype I] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (g : TerminalRewardGame S I A) : Semantics g where
  strategy_nonempty := strategy_nonempty g.arena
  law := runLaw g.arena
  probability _ _ := inferInstance
  cylinder := runLaw_cylinder g.arena
  realizable := ae_isRun_runLaw g.arena
  unique σ s₀ μ _ h := eq_runLaw g.arena σ s₀ μ h
  reward_measurable := measurable_runReward g
  reward_integrable σ s₀ i := integrable_runReward g (runLaw g.arena σ s₀) i

end Cslib.ConcurrentTerminalRewardGamesWanted
