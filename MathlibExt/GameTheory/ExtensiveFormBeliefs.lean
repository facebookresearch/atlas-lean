/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormSubgame
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

/-!
# Reach probabilities and Bayes beliefs at information cells of extensive-form games

For a behavior profile `σ` of a finite `ExtensiveFormGame`, the reach probability of a node
occurrence `o` is the mass, under the actual terminal-history law `behaviorDistribution σ`, of
the terminal histories that extend `o` (`occurrenceReach`). It is `1` at the root, multiplies
by the chance or behavior probability of each branch taken (`occurrenceReach_chance_some`,
`occurrenceReach_decision_some`), and at a terminal occurrence it is the probability of that
terminal history (`occurrenceReach_leafOccurrence`).

Node masses of a whole tree need not form a probability distribution: along a single path
every node is reached together. Two occurrences are comparable whenever some terminal history
extends both (`isBelow_total_of_common_extension`), so the reach events of an information cell
are disjoint when no two of its occurrences lie on one path (`NoAbsentmindedness`). Under that
hypothesis the reach probabilities of the cell's occurrences add up to the probability that play
enters the cell (`sum_occurrenceReach_cellOccurrences`), at most `1`. With repeated visits to a
cell the sum can exceed `1`, and then it differs from the probability of entering the cell.

Beliefs at a cell are weights on occurrences that vanish off the cell and sum to `1`
(`IsBeliefAt`). `cellReach` is the sum of the real reach weights `occurrenceReachReal` over the
occurrences of the cell, written as the `finiteEvidence` of the reach weights against the cell
indicator; the reach weights are not assumed to be normalized. Bayes consistency requires, for
each occurrence `o` of the cell, `μ o * cellReach = occurrenceReachReal o`, and imposes no
condition off the cell. `cellPosterior` is the cell-indicator-weighted reach of each occurrence
divided by `cellReach`: it sums to `1` when `cellReach` is positive, and it is the zero function
when `cellReach` is zero. When the cell is reached, `cellPosterior` is the unique consistent
belief. Under no absentmindedness, and when play enters the cell with positive probability, it
is the conditional probability of passing through each occurrence given that play enters the
cell (`cellPosterior_eq_occurrenceReach_div_enterProb`). When the cell is not reached the
identity is silent and the zero function `cellPosterior` is not a belief. Perfect recall, which
rules out absentmindedness, is not assumed or defined here.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Definition
  200.1 (extensive games with imperfect information) and §12.1 (beliefs at information sets);
  Definitions 222.1, 224.1, 224.2 and 225.1 (assessments, consistency and sequential
  equilibrium) are cited only to distinguish them from the on-path condition stated here.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open MathlibExt.Probability.Statistics.Bayesian

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-! ### Comparability of occurrences along terminal histories -/

theorem eq_of_isBelow_chance_some_some {n : ℕ} {law : PMF (Fin n)}
    {next : Fin n → ExtensiveFormGame ι I A} {a b : Fin n} {r : (next a).Occurrence}
    {x : (next b).Occurrence}
    (h : (ExtensiveFormGame.chance law next).IsBelow (some ⟨a, r⟩) (some ⟨b, x⟩)) : a = b := by
  obtain ⟨s, hs⟩ := h
  exact (Sigma.mk.inj (Option.some.inj hs)).1

theorem isBelow_chance_some_some_iff {n : ℕ} {law : PMF (Fin n)}
    {next : Fin n → ExtensiveFormGame ι I A} {a : Fin n} {r x : (next a).Occurrence} :
    (ExtensiveFormGame.chance law next).IsBelow (some ⟨a, r⟩) (some ⟨a, x⟩) ↔
      (next a).IsBelow r x := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, eq_of_heq (Sigma.mk.inj (Option.some.inj hs)).2⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem eq_of_isBelow_decision_some_some {i : ι} {h : I i}
    {next : A i h → ExtensiveFormGame ι I A} {a b : A i h} {r : (next a).Occurrence}
    {x : (next b).Occurrence}
    (hb : (ExtensiveFormGame.decision i h next).IsBelow (some ⟨a, r⟩) (some ⟨b, x⟩)) :
    a = b := by
  obtain ⟨s, hs⟩ := hb
  exact (Sigma.mk.inj (Option.some.inj hs)).1

theorem isBelow_decision_some_some_iff {i : ι} {h : I i}
    {next : A i h → ExtensiveFormGame ι I A} {a : A i h} {r x : (next a).Occurrence} :
    (ExtensiveFormGame.decision i h next).IsBelow (some ⟨a, r⟩) (some ⟨a, x⟩) ↔
      (next a).IsBelow r x := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, eq_of_heq (Sigma.mk.inj (Option.some.inj hs)).2⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

/-- Two occurrences with a common extension lie on one path: one extends the other. -/
theorem isBelow_total_of_common_extension {t : ExtensiveFormGame ι I A} {o o' x : t.Occurrence}
    (h : t.IsBelow o x) (h' : t.IsBelow o' x) : t.IsBelow o o' ∨ t.IsBelow o' o := by
  induction t with
  | terminal _ => exact Or.inl ⟨o', rfl⟩
  | chance law next ih =>
    rcases o with _ | ⟨a, r⟩
    · exact Or.inl ((ExtensiveFormGame.chance law next).isBelow_root o')
    rcases o' with _ | ⟨a', r'⟩
    · exact Or.inr ((ExtensiveFormGame.chance law next).isBelow_root _)
    rcases x with _ | ⟨b, y⟩
    · obtain ⟨s, hs⟩ := h
      exact (Option.some_ne_none _ hs).elim
    obtain rfl := eq_of_isBelow_chance_some_some h
    obtain rfl := eq_of_isBelow_chance_some_some h'
    rcases ih _ (isBelow_chance_some_some_iff.1 h) (isBelow_chance_some_some_iff.1 h') with
      hb | hb
    · exact Or.inl (isBelow_chance_some_some_iff.2 hb)
    · exact Or.inr (isBelow_chance_some_some_iff.2 hb)
  | decision i hi next ih =>
    rcases o with _ | ⟨a, r⟩
    · exact Or.inl ((ExtensiveFormGame.decision i hi next).isBelow_root o')
    rcases o' with _ | ⟨a', r'⟩
    · exact Or.inr ((ExtensiveFormGame.decision i hi next).isBelow_root _)
    rcases x with _ | ⟨b, y⟩
    · obtain ⟨s, hs⟩ := h
      exact (Option.some_ne_none _ hs).elim
    obtain rfl := eq_of_isBelow_decision_some_some h
    obtain rfl := eq_of_isBelow_decision_some_some h'
    rcases ih _ (isBelow_decision_some_some_iff.1 h) (isBelow_decision_some_some_iff.1 h') with
      hb | hb
    · exact Or.inl (isBelow_decision_some_some_iff.2 hb)
    · exact Or.inr (isBelow_decision_some_some_iff.2 hb)

/-! ### Reach probabilities under the actual terminal-history law -/

/-- The probability that behavior play `σ` passes through the occurrence `o`: the mass, under
the terminal-history law `behaviorDistribution σ t`, of the terminal histories extending `o`. -/
noncomputable def occurrenceReach (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (o : t.Occurrence) : ENNReal :=
  (t.behaviorDistribution σ).toOuterMeasure {l | t.IsBelow o (t.leafOccurrence l)}

theorem occurrenceReach_root (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A) :
    t.occurrenceReach σ t.root = 1 := by
  rw [occurrenceReach, PMF.toOuterMeasure_apply_eq_one_iff]
  intro l _
  exact t.isBelow_root _

theorem occurrenceReach_le_one (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (o : t.Occurrence) : t.occurrenceReach σ o ≤ 1 := by
  rw [occurrenceReach, PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun l => Set.indicator_le_self _ _ l).trans_eq
    (t.behaviorDistribution σ).tsum_coe

theorem occurrenceReach_ne_top (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (o : t.Occurrence) : t.occurrenceReach σ o ≠ ⊤ :=
  ((t.occurrenceReach_le_one σ o).trans_lt ENNReal.one_lt_top).ne

/-- Mass of a set under a branch-then-continue law, when the set only meets branch `a`. -/
private theorem toOuterMeasure_bind_sigma {α : Type*} {β : α → Type*} (p : PMF α)
    (q : ∀ a, PMF (β a)) (s : Set (Σ a, β a)) (a : α) (hs : ∀ b, b ≠ a → ∀ x, ⟨b, x⟩ ∉ s) :
    (p.bind fun b => (q b).map (Sigma.mk b)).toOuterMeasure s =
      p a * (q a).toOuterMeasure {x | ⟨a, x⟩ ∈ s} := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single a]
  · rw [PMF.toOuterMeasure_map_apply]
    rfl
  · intro b hb
    have hempty : Sigma.mk b ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun x (hx : (⟨b, x⟩ : Σ a, β a) ∈ s) => hs b hb x hx
    rw [PMF.toOuterMeasure_map_apply, hempty]
    simp

/-- Passing through a child occurrence of a chance node multiplies by the chance probability. -/
theorem occurrenceReach_chance_some (σ : ∀ i, BehaviorStrategy A i) {n : ℕ} (law : PMF (Fin n))
    (next : Fin n → ExtensiveFormGame ι I A) (a : Fin n) (r : (next a).Occurrence) :
    (ExtensiveFormGame.chance law next).occurrenceReach σ (some ⟨a, r⟩) =
      law a * (next a).occurrenceReach σ r := by
  refine (toOuterMeasure_bind_sigma law (fun b => (next b).behaviorDistribution σ) _ a
    fun b hb x hx => hb (eq_of_isBelow_chance_some_some hx).symm).trans ?_
  congr 2
  ext l
  exact isBelow_chance_some_some_iff

/-- Passing through a child occurrence of a decision node multiplies by the behavior
probability of the action taken. -/
theorem occurrenceReach_decision_some (σ : ∀ i, BehaviorStrategy A i) (i : ι) (h : I i)
    (next : A i h → ExtensiveFormGame ι I A) (a : A i h) (r : (next a).Occurrence) :
    (ExtensiveFormGame.decision i h next).occurrenceReach σ (some ⟨a, r⟩) =
      σ i h a * (next a).occurrenceReach σ r := by
  refine (toOuterMeasure_bind_sigma (σ i h) (fun b => (next b).behaviorDistribution σ) _ a
    fun b hb x hx => hb (eq_of_isBelow_decision_some_some hx).symm).trans ?_
  congr 2
  ext l
  exact isBelow_decision_some_some_iff

/-- At a terminal occurrence the reach probability is the probability of that terminal
history. -/
theorem occurrenceReach_leafOccurrence (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (l : t.Leaf) :
    t.occurrenceReach σ (t.leafOccurrence l) = t.behaviorDistribution σ l := by
  have hset : {l' | t.IsBelow (t.leafOccurrence l) (t.leafOccurrence l')} = {l} := by
    ext l'
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs⟩
      have : Subsingleton (t.subtreeAt (t.leafOccurrence l)).Occurrence := by
        rw [subtreeAt_leafOccurrence]
        exact inferInstanceAs (Subsingleton PUnit)
      rw [Subsingleton.elim s (t.subtreeAt (t.leafOccurrence l)).root, graft_root] at hs
      exact (t.leafOccurrence_injective hs).symm
    · rintro rfl
      exact t.isBelow_refl _
  rw [occurrenceReach, hset, PMF.toOuterMeasure_apply_singleton]

/-! ### Information cells -/

/-- The occurrence `o` is a decision occurrence of the information cell `c`. -/
def InCell (t : ExtensiveFormGame ι I A) (c : Σ i, I i) (o : t.Occurrence) : Prop :=
  (t.subtreeAt o).rootLabel = some c

open scoped Classical in
/-- The occurrences of the information cell `c`. -/
noncomputable def cellOccurrences [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (c : Σ i, I i) : Finset t.Occurrence :=
  Finset.univ.filter (t.InCell c)

theorem mem_cellOccurrences [∀ i h, Fintype (A i h)] {t : ExtensiveFormGame ι I A}
    {c : Σ i, I i} {o : t.Occurrence} : o ∈ t.cellOccurrences c ↔ t.InCell c o := by
  classical
  simp [cellOccurrences]

/-- No absentmindedness at the cell `c`: no two distinct occurrences of `c` lie on one path. -/
def NoAbsentmindedness (t : ExtensiveFormGame ι I A) (c : Σ i, I i) : Prop :=
  ∀ o o', t.InCell c o → t.InCell c o' → t.IsBelow o o' → o = o'

/-- The probability that behavior play enters the cell `c`. -/
noncomputable def enterProb (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (c : Σ i, I i) : ENNReal :=
  (t.behaviorDistribution σ).toOuterMeasure
    {l | ∃ o, t.InCell c o ∧ t.IsBelow o (t.leafOccurrence l)}

theorem enterProb_le_one (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (c : Σ i, I i) : t.enterProb σ c ≤ 1 := by
  rw [enterProb, PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun l => Set.indicator_le_self _ _ l).trans_eq
    (t.behaviorDistribution σ).tsum_coe

/-- **Disjoint reach events**: without absentmindedness, the reach probabilities of a cell's
occurrences add up to the probability that play enters the cell. -/
theorem sum_occurrenceReach_cellOccurrences [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) {c : Σ i, I i} (hc : t.NoAbsentmindedness c) :
    ∑ o ∈ t.cellOccurrences c, t.occurrenceReach σ o = t.enterProb σ c := by
  classical
  simp only [occurrenceReach, enterProb, PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ∃ o, t.InCell c o ∧ t.IsBelow o (t.leafOccurrence l)
  · obtain ⟨o₀, ho₀, hb₀⟩ := hl
    rw [Set.indicator_of_mem (show l ∈ {l | ∃ o, t.InCell c o ∧
      t.IsBelow o (t.leafOccurrence l)} from ⟨o₀, ho₀, hb₀⟩), Finset.sum_eq_single o₀]
    · exact Set.indicator_of_mem (show l ∈ {l | t.IsBelow o₀ (t.leafOccurrence l)} from hb₀) _
    · intro o ho hne
      refine Set.indicator_of_notMem (fun hb => ?_) _
      have hb' : t.IsBelow o (t.leafOccurrence l) := hb
      rcases isBelow_total_of_common_extension hb₀ hb' with h | h
      · exact hne (hc o₀ o ho₀ (mem_cellOccurrences.1 ho) h).symm
      · exact hne (hc o o₀ (mem_cellOccurrences.1 ho) ho₀ h)
    · exact fun h => absurd (mem_cellOccurrences.2 ho₀) h
  · rw [Set.indicator_of_notMem hl]
    exact Finset.sum_eq_zero fun o ho =>
      Set.indicator_of_notMem (fun hb => hl ⟨o, mem_cellOccurrences.1 ho, hb⟩) _

/-! ### Beliefs and Bayes consistency at a cell -/

/-- The reach probability of an occurrence as a real weight. -/
noncomputable def occurrenceReachReal (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (o : t.Occurrence) : ℝ :=
  (t.occurrenceReach σ o).toReal

open scoped Classical in
/-- The indicator of the occurrences of the cell `c`, as a likelihood. -/
noncomputable def cellIndicator (t : ExtensiveFormGame ι I A) (c : Σ i, I i)
    (o : t.Occurrence) : ℝ :=
  if t.InCell c o then 1 else 0

/-- The reach weight of the cell `c`: the sum of `occurrenceReachReal` over the occurrences of
`c` (`cellReach_eq_sum`), written as the evidence of the cell indicator under the reach weights,
which are not assumed to be normalized. Without absentmindedness it is the probability of
entering `c` (`cellReach_eq_toReal_enterProb`); with repeated visits it can differ from it. -/
noncomputable def cellReach [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (c : Σ i, I i) : ℝ :=
  finiteEvidence (t.occurrenceReachReal σ) (t.cellIndicator c)

/-- The Bayes update of the reach weights on the cell `c`: the cell-indicator-weighted reach of
each occurrence divided by `cellReach`. It sums to `1` when `cellReach` is positive
(`isBeliefAt_cellPosterior`) and is the zero function when `cellReach` is zero. -/
noncomputable def cellPosterior [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (c : Σ i, I i) : t.Occurrence → ℝ :=
  finitePosterior (t.occurrenceReachReal σ) (t.cellIndicator c)

theorem occurrenceReachReal_nonneg (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)
    (o : t.Occurrence) : 0 ≤ t.occurrenceReachReal σ o :=
  ENNReal.toReal_nonneg

theorem cellIndicator_nonneg (t : ExtensiveFormGame ι I A) (c : Σ i, I i) (o : t.Occurrence) :
    0 ≤ t.cellIndicator c o := by
  unfold cellIndicator
  split_ifs <;> norm_num

theorem cellReach_eq_sum [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (c : Σ i, I i) :
    t.cellReach σ c = ∑ o ∈ t.cellOccurrences c, t.occurrenceReachReal σ o := by
  classical
  simp [cellReach, finiteEvidence, cellIndicator, cellOccurrences, Finset.sum_filter]

theorem cellReach_nonneg [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (c : Σ i, I i) : 0 ≤ t.cellReach σ c :=
  finiteEvidence_nonneg (t.occurrenceReachReal_nonneg σ) (t.cellIndicator_nonneg c)

/-- Without absentmindedness the reach weight of a cell is the probability of entering it. -/
theorem cellReach_eq_toReal_enterProb [∀ i h, Fintype (A i h)]
    (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A) {c : Σ i, I i}
    (hc : t.NoAbsentmindedness c) : t.cellReach σ c = (t.enterProb σ c).toReal := by
  rw [cellReach_eq_sum, ← t.sum_occurrenceReach_cellOccurrences σ hc,
    ENNReal.toReal_sum fun o _ => t.occurrenceReach_ne_top σ o]
  rfl

/-- A belief at the cell `c`: nonnegative weights on occurrences, zero off the cell, summing
to `1`. -/
def IsBeliefAt [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A) (c : Σ i, I i)
    (μ : t.Occurrence → ℝ) : Prop :=
  (∀ o, 0 ≤ μ o) ∧ (∀ o, ¬ t.InCell c o → μ o = 0) ∧ ∑ o, μ o = 1

/-- Bayes consistency at the cell `c` as a division-free mass identity: for each occurrence `o`
of `c`, `μ o * t.cellReach σ c = t.occurrenceReachReal σ o`. It imposes no condition on `μ` off
`c`, and at a cell of zero reach weight it imposes nothing. -/
def IsBayesConsistentAt [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i)
    (t : ExtensiveFormGame ι I A) (c : Σ i, I i) (μ : t.Occurrence → ℝ) : Prop :=
  ∀ o, t.InCell c o → μ o * t.cellReach σ c = t.occurrenceReachReal σ o

variable [∀ i h, Fintype (A i h)] (σ : ∀ i, BehaviorStrategy A i) (t : ExtensiveFormGame ι I A)

theorem isBeliefAt_cellPosterior {c : Σ i, I i} (hpos : 0 < t.cellReach σ c) :
    t.IsBeliefAt c (t.cellPosterior σ c) := by
  classical
  refine ⟨finitePosterior_nonneg (t.occurrenceReachReal_nonneg σ) (t.cellIndicator_nonneg c),
    fun o ho => finitePosterior_eq_zero_of_mul_eq_zero ?_, sum_finitePosterior hpos.ne'⟩
  simp [cellIndicator, ho]

theorem isBayesConsistentAt_cellPosterior {c : Σ i, I i} (hne : t.cellReach σ c ≠ 0) :
    t.IsBayesConsistentAt σ c (t.cellPosterior σ c) := by
  classical
  intro o ho
  have hne' : finiteEvidence (t.occurrenceReachReal σ) (t.cellIndicator c) ≠ 0 := hne
  simp only [cellPosterior, finitePosterior, cellReach, cellIndicator, ho, ↓reduceIte, mul_one]
  exact div_mul_cancel₀ _ hne'

/-- **Uniqueness**: at a reached cell, a consistent belief is the normalized Bayes update of the
reach weights. -/
theorem eq_cellPosterior {c : Σ i, I i} {μ : t.Occurrence → ℝ} (hne : t.cellReach σ c ≠ 0)
    (hμ : t.IsBeliefAt c μ) (h : t.IsBayesConsistentAt σ c μ) : μ = t.cellPosterior σ c := by
  classical
  funext o
  have hne' : finiteEvidence (t.occurrenceReachReal σ) (t.cellIndicator c) ≠ 0 := hne
  by_cases ho : t.InCell c o
  · simp only [cellPosterior, finitePosterior, cellIndicator, ho, ↓reduceIte, mul_one]
    rw [eq_div_iff hne']
    exact h o ho
  · rw [hμ.2.1 o ho]
    symm
    exact finitePosterior_eq_zero_of_mul_eq_zero (by simp [cellIndicator, ho])

/-- **Silence off path**: at a cell of zero reach every assignment is consistent. -/
theorem isBayesConsistentAt_of_cellReach_eq_zero {c : Σ i, I i} (h0 : t.cellReach σ c = 0)
    (μ : t.Occurrence → ℝ) : t.IsBayesConsistentAt σ c μ := by
  intro o ho
  rw [h0, mul_zero]
  rw [cellReach_eq_sum] at h0
  exact ((Finset.sum_eq_zero_iff_of_nonneg fun o _ => t.occurrenceReachReal_nonneg σ o).1 h0 o
    (mem_cellOccurrences.2 ho)).symm

/-- At a cell of zero reach the totalized quotient is the zero function, not a belief. -/
theorem not_isBeliefAt_cellPosterior_of_cellReach_eq_zero {c : Σ i, I i}
    (h0 : t.cellReach σ c = 0) : ¬ t.IsBeliefAt c (t.cellPosterior σ c) := by
  rintro ⟨-, -, hsum⟩
  simp [cellPosterior, finitePosterior_eq_zero_of_finiteEvidence_eq_zero h0] at hsum

/-- Without absentmindedness, at a cell entered with positive probability, the Bayes update is a
belief and gives each occurrence of the cell the conditional probability of passing through it
given that play enters the cell. The positivity hypothesis keeps `0 / 0` from being read as a
belief. -/
theorem cellPosterior_eq_occurrenceReach_div_enterProb {c : Σ i, I i}
    (hc : t.NoAbsentmindedness c) (hpos : 0 < (t.enterProb σ c).toReal) :
    t.IsBeliefAt c (t.cellPosterior σ c) ∧ ∀ o, t.InCell c o →
      t.cellPosterior σ c o = (t.occurrenceReach σ o).toReal / (t.enterProb σ c).toReal := by
  classical
  have hE := t.cellReach_eq_toReal_enterProb σ hc
  refine ⟨t.isBeliefAt_cellPosterior σ (hE ▸ hpos), fun o ho => ?_⟩
  rw [← hE]
  simp only [cellPosterior, finitePosterior, cellIndicator, ho, ↓reduceIte, mul_one]
  rfl

end ExtensiveFormGame

end MathlibExt.GameTheory
