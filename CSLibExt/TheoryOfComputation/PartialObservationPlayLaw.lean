/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PartialObservationStochasticGames
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The play law of a partial-observation stochastic game

For an initial state `s` and randomized strategies `σ` and `π` of the two players, this module
constructs the probability measure on plays (`playLaw`) that `PlayLaw` specifies: the cylinder of
each finite prefix starting at `s` has the product of the players' action probabilities and the
transition probabilities along the prefix (`historyProbability`), and the cylinder of any other
prefix has probability `0`.

## Main definitions

* `playLaw`: the play law of a game.

## Implementation notes

A play is read as a sequence of steps, the step at time `j + 1` being the two actions at time `j`
and the state at time `j + 1`; the step at time `0` carries the initial state and two actions that
no prefix reads. Given the steps at times `0, …, n`, the next step has the distribution in which
the players choose their actions independently by `σ` and `π` at the finite prefix that those
steps form, and the next state follows the transition function. The law of the sequences of
steps is Mathlib's Ionescu–Tulcea trajectory measure of these one-step kernels
(`ProbabilityTheory.Kernel.trajMeasure`), started from the point mass at `s`, and the play law is
its image under the map that reads a play off a sequence of steps. A sequence with a move of
probability zero is no play; the map sends it to a fixed play, and these sequences have
probability `0`.

On the cylinder of a prefix of length `n + 1`, the identity of
`ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure` at time `n`
gives the value on the cylinder of the prefix of length `n` times the probability of the last
step, which proves the cylinder values by induction on `n`. The cylinders of finite prefixes are a
π-system generating the σ-algebra on plays, so a play law is unique (`PlayLaw.law_eq`), and
almost-sure and positive winning do not depend on the play law (`almostSureWinning_iff_playLaw`,
`positiveWinning_iff_playLaw`). The states and the actions carry the discrete σ-algebras.
Supporting public lemmas: `PlayLaw.law_eq`, `almostSureWinning_iff_playLaw` and
`positiveWinning_iff_playLaw`.

## References

* K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and
  Computation 245 (2015), 3–16, <https://doi.org/10.1016/j.ic.2015.06.003>; numbering of
  arXiv:1006.0673v3 (the version read): Section 2, "Almost-sure winning, positive winning, and
  value function".
-/

public section

namespace Cslib.PartialObservationStochasticGamesWanted

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

variable {G : Game}

-- The discrete σ-algebras on the states and the actions of a game.
private abbrev stateMeasurableSpace (G : Game) : MeasurableSpace G.State := ⊤

private abbrev action₁MeasurableSpace (G : Game) : MeasurableSpace G.Action₁ := ⊤

private abbrev action₂MeasurableSpace (G : Game) : MeasurableSpace G.Action₂ := ⊤

attribute [local instance] stateMeasurableSpace action₁MeasurableSpace action₂MeasurableSpace

/-! ### Sequences of steps -/

-- One step of a play: the actions of both players and the state they lead to.
private abbrev Step (G : Game) := G.Action₁ × G.Action₂ × G.State

-- The move from time `j` to time `j + 1` of a sequence of steps has positive probability.
private def LegalAt (ω : ℕ → Step G) (j : ℕ) : Prop :=
  0 < G.transition (ω j).2.2 (ω (j + 1)).1 (ω (j + 1)).2.1 (ω (j + 1)).2.2

-- The finite prefix of length `n` that a sequence of steps forms when its first `n` moves have
-- positive probability.
private def historyOf (ω : ℕ → Step G) (n : ℕ) (hω : ∀ j < n, LegalAt ω j) : History G n where
  states j := (ω j).2.2
  actions₁ j := (ω (j + 1)).1
  actions₂ j := (ω (j + 1)).2.1
  legal j := hω j j.isLt

-- The play that a sequence of steps forms when all its moves have positive probability.
private def playOf (ω : ℕ → Step G) (hω : ∀ j, LegalAt ω j) : Play G where
  states j := (ω j).2.2
  actions₁ j := (ω (j + 1)).1
  actions₂ j := (ω (j + 1)).2.1
  legal j := hω j

-- Two finite prefixes with the same states and actions are equal.
private lemma history_ext {n : ℕ} {h k : History G n} (hs : h.states = k.states)
    (ha₁ : h.actions₁ = k.actions₁) (ha₂ : h.actions₂ = k.actions₂) : h = k := by
  cases h
  cases k
  cases hs
  cases ha₁
  cases ha₂
  rfl

-- States from `s` along moves of positive probability under the actions `a` and `b`.
private noncomputable def defaultStates (s : G.State) (a : G.Action₁) (b : G.Action₂) :
    ℕ → G.State
  | 0 => s
  | n + 1 => (G.transition (defaultStates s a b n) a b).support_nonempty.some

-- A play from `s` in which the players always choose `a` and `b`.
private noncomputable def defaultPlay (s : G.State) (a : G.Action₁) (b : G.Action₂) :
    Play G where
  states := defaultStates s a b
  actions₁ _ := a
  actions₂ _ := b
  legal _ := pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 (Set.Nonempty.some_mem _))

-- The play that a sequence of steps forms, or `p₀` when one of its moves has probability zero.
private noncomputable def toPlay (p₀ : Play G) (ω : ℕ → Step G) : Play G := by
  classical
  exact if hω : ∀ j, LegalAt ω j then playOf ω hω else p₀

-- The sequences of steps whose states at times `0, …, n` and whose actions at times
-- `0, …, n - 1`, read one step later, are those of `h`.
private def prefixEvent {n : ℕ} (h : History G n) : Set (ℕ → Step G) :=
  {ω | (∀ j : Fin (n + 1), (ω j).2.2 = h.states j) ∧
    ∀ j : Fin n, (ω (j + 1)).1 = h.actions₁ j ∧ (ω (j + 1)).2.1 = h.actions₂ j}

private lemma prefix_playOf_eq_iff (ω : ℕ → Step G) (hω : ∀ j, LegalAt ω j) {n : ℕ}
    (h : History G n) : (playOf ω hω).prefix n = h ↔ ω ∈ prefixEvent h := by
  constructor
  · rintro rfl
    exact ⟨fun j => rfl, fun j => ⟨rfl, rfl⟩⟩
  · rintro ⟨hs, ha⟩
    exact history_ext (funext hs) (funext fun j => (ha j).1) (funext fun j => (ha j).2)

private lemma prefixEvent_congr {n : ℕ} (h : History G n) {ω ω' : ℕ → Step G}
    (hωω' : ∀ i ≤ n, ω i = ω' i) : ω ∈ prefixEvent h ↔ ω' ∈ prefixEvent h := by
  have hs (j : Fin (n + 1)) : ω j = ω' j := hωω' j (Nat.lt_succ_iff.1 j.isLt)
  have ha (j : Fin n) : ω (j + 1) = ω' (j + 1) := hωω' (j + 1) j.isLt
  simp only [prefixEvent, Set.mem_ofPred_eq, hs, ha]

private lemma legalAt_of_mem_prefixEvent {n : ℕ} {h : History G n} {ω : ℕ → Step G}
    (hω : ω ∈ prefixEvent h) : ∀ j < n, LegalAt ω j := by
  intro j hj
  have h1 := hω.1 ⟨j, by omega⟩
  have h2 := hω.1 ⟨j + 1, by omega⟩
  obtain ⟨h3, h4⟩ := hω.2 ⟨j, hj⟩
  have := h.legal ⟨j, hj⟩
  simp only at h1 h2 h3 h4
  unfold LegalAt
  rw [h1, h2, h3, h4]
  exact this

private lemma historyOf_eq {n : ℕ} {h : History G n} {ω : ℕ → Step G}
    (hω : ω ∈ prefixEvent h) : historyOf ω n (legalAt_of_mem_prefixEvent hω) = h :=
  history_ext (funext hω.1) (funext fun j => (hω.2 j).1) (funext fun j => (hω.2 j).2)

private lemma prefixEvent_succ {n : ℕ} (h : History G (n + 1)) :
    prefixEvent h = prefixEvent (h.take n n.le_succ) ∩
      {ω | ω (n + 1) = (h.actions₁ (Fin.last n), h.actions₂ (Fin.last n),
        h.states (Fin.last (n + 1)))} := by
  ext ω
  simp only [prefixEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ' (n := n + 1),
    Fin.forall_fin_succ' (n := n), Prod.ext_iff]
  constructor
  · rintro ⟨⟨hs, hl⟩, ha, ha'⟩
    exact ⟨⟨hs, ha⟩, ha'.1, ha'.2, hl⟩
  · rintro ⟨⟨hs, ha⟩, h1, h2, h3⟩
    exact ⟨⟨hs, h3⟩, ha, h1, h2⟩

/-! ### Measurability -/

private lemma measurableSet_legal : MeasurableSet {ω : ℕ → Step G | ∀ j, LegalAt ω j} := by
  refine Measurable.setOf (Measurable.forall fun j => ?_)
  have hf : Measurable fun p : Step G × Step G =>
      0 < G.transition p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := Measurable.of_discrete
  have hj : Measurable fun ω : ℕ → Step G => ω j := measurable_pi_apply j
  have hj' : Measurable fun ω : ℕ → Step G => ω (j + 1) := measurable_pi_apply (j + 1)
  exact hf.comp (hj.prodMk hj')

private lemma measurableSet_prefixEvent {n : ℕ} (h : History G n) :
    MeasurableSet (prefixEvent h) := by
  refine Measurable.setOf (Measurable.and (Measurable.forall fun j => ?_)
    (Measurable.forall fun j => ?_))
  · have hf : Measurable fun x : Step G => x.2.2 = h.states j := Measurable.of_discrete
    have hj : Measurable fun ω : ℕ → Step G => ω j := measurable_pi_apply _
    exact hf.comp hj
  · have hf : Measurable fun x : Step G => x.1 = h.actions₁ j ∧ x.2.1 = h.actions₂ j :=
      Measurable.of_discrete
    have hj : Measurable fun ω : ℕ → Step G => ω (j + 1) := measurable_pi_apply _
    exact hf.comp hj

private lemma measurableSet_cylinder {n : ℕ} (h : History G n) : MeasurableSet (cylinder h) :=
  MeasurableSpace.measurableSet_generateFrom ⟨⟨n, h⟩, rfl⟩

private lemma measurable_toPlay (p₀ : Play G) : Measurable (toPlay p₀) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨n, h⟩, rfl⟩
  have hpre : toPlay p₀ ⁻¹' cylinder h =
      ({ω | ∀ j, LegalAt ω j} ∩ prefixEvent h) ∪
        ({ω | ∀ j, LegalAt ω j}ᶜ ∩ {_ω | p₀ ∈ cylinder h}) := by
    ext ω
    by_cases hω : ∀ j, LegalAt ω j
    · simp only [Set.mem_preimage, toPlay, hω, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, implies_true, true_and, Set.mem_compl_iff, not_true_eq_false,
        false_and, or_false]
      exact prefix_playOf_eq_iff ω hω h
    · simp only [Set.mem_preimage, toPlay, hω, ↓reduceDIte, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, false_and, Set.mem_compl_iff, not_false_eq_true, true_and,
        false_or]
  rw [hpre]
  exact (measurableSet_legal.inter (measurableSet_prefixEvent h)).union
    (measurableSet_legal.compl.inter (MeasurableSet.const _))

/-! ### One step -/

-- The distribution of both actions and the next state after the finite prefix `h`: the players
-- choose their actions independently by `σ` and `π`, and the next state follows the transition
-- function.
private noncomputable def stepPMF (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂) {n : ℕ}
    (h : History G n) : PMF (Step G) :=
  PMF.ofFintype (fun x => σ n h x.1 * π n h x.2.1 *
      G.transition (h.states (Fin.last n)) x.1 x.2.1 x.2.2) (by
    have hT (a : G.Action₁) (b : G.Action₂) :
        ∑ t, G.transition (h.states (Fin.last n)) a b t = 1 := by
      simpa [tsum_fintype] using PMF.tsum_coe (G.transition (h.states (Fin.last n)) a b)
    have hσ : ∑ a, σ n h a = 1 := by simpa [tsum_fintype] using PMF.tsum_coe (σ n h)
    have hπ : ∑ b, π n h b = 1 := by simpa [tsum_fintype] using PMF.tsum_coe (π n h)
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hT, mul_one, ← Finset.mul_sum, hπ, mul_one,
      hσ])

-- The distribution of the step after the steps of `ω` at times `0, …, n`: `stepPMF` at the
-- finite prefix they form, or, when one of their moves has probability zero, the actions `a` and
-- `b` and a next state drawn from the transition function.
private noncomputable def nextPMF (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (ω : ℕ → Step G) (n : ℕ) : PMF (Step G) := by
  classical
  exact if hω : ∀ j < n, LegalAt ω j then stepPMF σ π (historyOf ω n hω)
    else (G.transition (ω n).2.2 a b).map fun t => (a, b, t)

-- Every step that `nextPMF` may give moves with positive probability.
private lemma pos_of_mem_support_nextPMF (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (ω : ℕ → Step G) (n : ℕ) {y : Step G}
    (hy : y ∈ (nextPMF σ π a b ω n).support) :
    0 < G.transition (ω n).2.2 y.1 y.2.1 y.2.2 := by
  classical
  unfold nextPMF at hy
  split_ifs at hy with hω
  · rw [PMF.mem_support_iff] at hy
    refine pos_iff_ne_zero.2 fun h0 => hy ?_
    simp only [stepPMF, PMF.ofFintype_apply]
    change _ * _ * G.transition (ω n).2.2 y.1 y.2.1 y.2.2 = 0
    rw [h0, mul_zero]
  · rw [PMF.support_map] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 ht)

/-! ### The law of the sequences of steps -/

-- A sequence of steps extending an assignment of steps to the times `0, …, n`.
private def extendIic (n : ℕ) (x : ↥(Iic n) → Step G) : ℕ → Step G :=
  fun i => if h : i ≤ n then x ⟨i, mem_Iic.2 h⟩ else x ⟨n, mem_Iic.2 le_rfl⟩

private lemma extendIic_frestrictLe {n i : ℕ} (ω : ℕ → Step G) (hi : i ≤ n) :
    extendIic n (frestrictLe n ω) i = ω i := by
  simp [extendIic, hi, frestrictLe, Finset.restrict]

-- The kernel from the steps at times `0, …, n` to the step at time `n + 1`.
private noncomputable def stepKernel (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (n : ℕ) : Kernel (↥(Iic n) → Step G) (Step G) :=
  Kernel.ofFunOfCountable fun x => (nextPMF σ π a b (extendIic n x) n).toMeasure

private instance (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂) (a : G.Action₁)
    (b : G.Action₂) (n : ℕ) : IsMarkovKernel (stepKernel σ π a b n) :=
  ⟨fun x => by
    change IsProbabilityMeasure (nextPMF σ π a b (extendIic n x) n).toMeasure
    infer_instance⟩

-- The law of the sequences of steps from `s`: the Ionescu–Tulcea trajectory measure of the
-- one-step kernels, started from the point mass at the step with the actions `a` and `b` and the
-- state `s`.
private noncomputable def runLaw (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) : Measure (ℕ → Step G) :=
  Kernel.trajMeasure (X := fun _ => Step G) (Measure.dirac (a, b, s)) (stepKernel σ π a b)

private instance (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂) (a : G.Action₁)
    (b : G.Action₂) (s : G.State) : IsProbabilityMeasure (runLaw σ π a b s) := by
  unfold runLaw
  infer_instance

private lemma runLaw_map_zero (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) :
    (runLaw σ π a b s).map (fun ω => ω 0) = Measure.dirac (a, b, s) := by
  have h_decomp : (fun (ω : ℕ → Step G) => ω 0) =
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Step G)) ∘
        (Preorder.frestrictLe 0) := by
    funext ω
    rfl
  rw [h_decomp, ← Measure.map_map
    (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Step G)).measurable
    (Preorder.measurable_frestrictLe 0)]
  unfold runLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Step G)).measurable
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Step G)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

private lemma runLaw_compProd (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) (n : ℕ) :
    (runLaw σ π a b s).map (frestrictLe n) ⊗ₘ stepKernel σ π a b n =
      (runLaw σ π a b s).map (fun ω => (frestrictLe n ω, ω (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => Step G)
    (μ₀ := Measure.dirac (a, b, s)) (κ := stepKernel σ π a b) (a := n)

-- Almost every sequence of steps has only moves of positive probability.
private lemma ae_legal_runLaw (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) :
    ∀ᵐ ω ∂runLaw σ π a b s, ∀ j, LegalAt ω j := by
  refine ae_all_iff.2 fun n => ?_
  have hpair : Measurable fun ω : ℕ → Step G => (frestrictLe n ω, ω (n + 1)) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hD : MeasurableSet {p : (↥(Iic n) → Step G) × Step G |
      ¬ 0 < G.transition (p.1 ⟨n, mem_Iic.2 le_rfl⟩).2.2 p.2.1 p.2.2.1 p.2.2.2} :=
    MeasurableSet.of_discrete
  rw [ae_iff]
  change runLaw σ π a b s ((fun ω : ℕ → Step G => (frestrictLe n ω, ω (n + 1))) ⁻¹'
    {p : (↥(Iic n) → Step G) × Step G |
      ¬ 0 < G.transition (p.1 ⟨n, mem_Iic.2 le_rfl⟩).2.2 p.2.1 p.2.2.1 p.2.2.2}) = 0
  rw [← Measure.map_apply hpair hD, ← runLaw_compProd, Measure.compProd_apply hD]
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  change (nextPMF σ π a b (extendIic n x) n).toMeasure _ = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  intro y hy hyD
  have := pos_of_mem_support_nextPMF σ π a b (extendIic n x) n hy
  have hx : extendIic n x n = x ⟨n, mem_Iic.2 le_rfl⟩ := dite_eq_left le_rfl
  rw [hx] at this
  exact hyD this

-- The probability of a finite prefix of length `n + 1` is that of its prefix of length `n` times
-- the probability of its last step.
private lemma historyProbability_succ (s : G.State) (σ : Strategy G G.Action₁)
    (π : Strategy G G.Action₂) {n : ℕ} (h : History G (n + 1)) :
    historyProbability s σ π h = historyProbability s σ π (h.take n n.le_succ) *
      (σ n (h.take n n.le_succ) (h.actions₁ (Fin.last n)) *
        π n (h.take n n.le_succ) (h.actions₂ (Fin.last n)) *
        G.transition (h.states (Fin.last n).castSucc) (h.actions₁ (Fin.last n))
          (h.actions₂ (Fin.last n)) (h.states (Fin.last n).succ)) := by
  classical
  have h0 : (h.take n n.le_succ).states 0 = h.states 0 := rfl
  unfold historyProbability
  rw [h0]
  split_ifs with hs
  · rw [Fin.prod_univ_castSucc]
    rfl
  · rw [zero_mul]

-- The probability of the sequences of steps that agree with a finite prefix is the probability of
-- the prefix.
private lemma runLaw_prefixEvent (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) {n : ℕ} (h : History G n) :
    runLaw σ π a b s (prefixEvent h) = historyProbability s σ π h := by
  classical
  induction n with
  | zero =>
    have hE : prefixEvent h = (fun ω : ℕ → Step G => ω 0) ⁻¹' {y | y.2.2 = h.states 0} := by
      ext ω
      refine ⟨fun hω => hω.1 0, fun hω => ⟨fun j => ?_, fun j => j.elim0⟩⟩
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      exact hω
    rw [hE, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      runLaw_map_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    unfold historyProbability
    by_cases hs : h.states 0 = s
    · simp [hs, Set.indicator]
    · simp [hs, Set.indicator, Ne.symm hs]
  | succ n ih =>
    set h' := h.take n n.le_succ
    set pt : Step G := (h.actions₁ (Fin.last n), h.actions₂ (Fin.last n),
      h.states (Fin.last (n + 1)))
    set A : Set (↥(Iic n) → Step G) := {x | extendIic n x ∈ prefixEvent h'}
    have hpair : Measurable fun ω : ℕ → Step G => (frestrictLe n ω, ω (n + 1)) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hA : frestrictLe n ⁻¹' A = prefixEvent h' := by
      ext ω
      exact prefixEvent_congr h' fun i hi => extendIic_frestrictLe ω hi
    have hE : prefixEvent h = (fun ω : ℕ → Step G => (frestrictLe n ω, ω (n + 1))) ⁻¹'
        (A ×ˢ {pt}) := by
      rw [Set.mk_preimage_prod, hA, prefixEvent_succ]
      rfl
    have hkernel : ∀ x ∈ A, stepKernel σ π a b n x {pt} =
        σ n h' (h.actions₁ (Fin.last n)) * π n h' (h.actions₂ (Fin.last n)) *
          G.transition (h.states (Fin.last n).castSucc) (h.actions₁ (Fin.last n))
            (h.actions₂ (Fin.last n)) (h.states (Fin.last n).succ) := by
      intro x hx
      change (nextPMF σ π a b (extendIic n x) n).toMeasure {pt} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      unfold nextPMF
      rw [dite_eq_left (legalAt_of_mem_prefixEvent hx), historyOf_eq hx]
      simp only [stepPMF, PMF.ofFintype_apply, pt]
      rfl
    rw [hE, ← Measure.map_apply hpair ((MeasurableSet.of_discrete).prod
        (measurableSet_singleton _)), ← runLaw_compProd, Measure.compProd_apply_prod
        MeasurableSet.of_discrete (measurableSet_singleton _), setLIntegral_congr_fun
        MeasurableSet.of_discrete hkernel, setLIntegral_const,
      Measure.map_apply (measurable_frestrictLe n) MeasurableSet.of_discrete, hA, ih,
      historyProbability_succ, mul_comm]

/-! ### The play law -/

-- The image of the law of the sequences of steps under the map to plays gives every cylinder the
-- probability of its prefix.
private lemma map_toPlay_cylinder (σ : Strategy G G.Action₁) (π : Strategy G G.Action₂)
    (a : G.Action₁) (b : G.Action₂) (s : G.State) (p₀ : Play G) {n : ℕ} (h : History G n) :
    (runLaw σ π a b s).map (toPlay p₀) (cylinder h) = historyProbability s σ π h := by
  rw [Measure.map_apply (measurable_toPlay p₀) (measurableSet_cylinder h),
    ← runLaw_prefixEvent σ π a b s h]
  refine measure_congr ?_
  filter_upwards [ae_legal_runLaw σ π a b s] with ω hω
  simp only [Set.mem_preimage, toPlay, hω, implies_true, ↓reduceDIte]
  exact prefix_playOf_eq_iff ω hω h

-- The finite prefix of length `0` at `s`.
private def initialHistory (s : G.State) : History G 0 where
  states _ := s
  actions₁ := Fin.elim0
  actions₂ := Fin.elim0
  legal j := j.elim0

-- An action that `σ` may choose at `s` at the start, and one that `π` may choose.
private noncomputable def firstAction₁ (s : G.State) (σ : Strategy G G.Action₁) : G.Action₁ :=
  (σ 0 (initialHistory s)).support_nonempty.some

private noncomputable def firstAction₂ (s : G.State) (π : Strategy G G.Action₂) : G.Action₂ :=
  (π 0 (initialHistory s)).support_nonempty.some

/-- **Probability laws of plays.** Every finite concurrent partial-observation stochastic game
has a play law: for each initial state `s` and randomized strategies `σ` and `π` of the two
players, a probability measure on plays, with the σ-algebra generated by the cylinders of finite
play prefixes, that gives the cylinder of each finite prefix starting at `s` the product of both
players' independent action probabilities and the transition probabilities along the prefix,
and the cylinder of any other prefix probability `0`. The source defines these probabilities on
the Borel sets of plays in the product topology of the discrete finite states; the play events
of its Borel objectives are measurable for the cylinder σ-algebra used here.

Source: K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, "Randomness for free",
*Information and Computation* 245 (2015), 3–16, doi:10.1016/j.ic.2015.06.003;
Section 2 of arXiv:1006.0673v3. Conference version: *MFCS 2010*, LNCS 6281,
246–257, doi:10.1007/978-3-642-15155-2_23. -/
noncomputable def playLaw (G : Game) :
  PlayLaw G where
  law s σ π :=
    ⟨(runLaw σ π (firstAction₁ s σ) (firstAction₂ s π) s).map
      (toPlay (defaultPlay s (firstAction₁ s σ) (firstAction₂ s π))), inferInstance⟩
  cylinder_law s σ π _ h := map_toPlay_cylinder σ π _ _ s _ h

/-! ### Uniqueness -/

private lemma prefix_take (r : Play G) {n m : ℕ} (hnm : n ≤ m) :
    (r.prefix m).take n hnm = r.prefix n :=
  rfl

-- The cylinders of finite prefixes form a π-system.
private lemma isPiSystem_cylinders :
    IsPiSystem (Set.range fun h : Σ n, History G n => cylinder h.2) := by
  have key : ∀ {n m : ℕ} (h : History G n) (k : History G m), n ≤ m →
      (cylinder h ∩ cylinder k).Nonempty → cylinder h ∩ cylinder k = cylinder k := by
    intro n m h k hnm ⟨r, hr, hr'⟩
    refine Set.inter_eq_right.2 fun r' hr'' => ?_
    change r'.prefix n = h
    change r.prefix n = h at hr
    change r.prefix m = k at hr'
    change r'.prefix m = k at hr''
    rw [← prefix_take r' hnm, hr'', ← hr', prefix_take r hnm, hr]
  rintro _ ⟨⟨n, h⟩, rfl⟩ _ ⟨⟨m, k⟩, rfl⟩ hne
  rcases le_total n m with hnm | hmn
  · exact ⟨⟨m, k⟩, (key h k hnm hne).symm⟩
  · refine ⟨⟨n, h⟩, ?_⟩
    rw [Set.inter_comm] at hne ⊢
    exact (key k h hmn hne).symm

-- A play law is unique: probability measures on plays with the same value on every cylinder are
-- equal.
theorem PlayLaw.law_eq (M M' : PlayLaw G) : M.law = M'.law := by
  funext s σ π
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (Set.range fun h : Σ n, History G n => cylinder h.2) rfl
    isPiSystem_cylinders ?_ (by simp)
  rintro _ ⟨⟨n, h⟩, rfl⟩
  rw [M.cylinder_law, M'.cylinder_law]

-- Almost-sure winning under any play law is almost-sure winning under `playLaw G`.
theorem almostSureWinning_iff_playLaw (M : PlayLaw G) {s : G.State} {φ : Objective G}
    {σ : Strategy G G.Action₁} :
    almostSureWinning M s φ σ ↔ almostSureWinning (playLaw G) s φ σ := by
  unfold almostSureWinning
  rw [M.law_eq (playLaw G)]

-- Positive winning under any play law is positive winning under `playLaw G`.
theorem positiveWinning_iff_playLaw (M : PlayLaw G) {s : G.State} {φ : Objective G}
    {σ : Strategy G G.Action₁} :
    positiveWinning M s φ σ ↔ positiveWinning (playLaw G) s φ σ := by
  unfold positiveWinning
  rw [M.law_eq (playLaw G)]

end Cslib.PartialObservationStochasticGamesWanted
