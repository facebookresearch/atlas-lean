/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Functional weighted automata and quantitative language realizability
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.WithBot

/-!
# Functional weighted automata and quantitative language realizability

Weighted automata read finite words that end with a terminal symbol `⊣`. The value of an
accepting run is the sum, the average or the ratio of its weights, and the quantitative
language of an automaton maps a word to the largest value of its accepting runs, or to an
undefined value `⊥`, below every rational, when it has none. An automaton is functional when
all accepting runs on a word have the same value. In the realizability game the environment
and a controller alternate letters, the environment first, until the controller plays `⊣`; the
controller wins for a threshold `ν ≥ 0` when every play ends and has value above `ν`.

Words are lists, and the undefined value is the bottom element of `WithBot ℚ`. Runs exist only
on nonempty words, so the empty word has value `⊥`. The definitions do not need the alphabet to
be finite; the states form a `Fintype`, so a word has finitely many runs.

## References

- Emmanuel Filiot, Raffaella Gentilini, Jean-François Raskin, *Quantitative languages defined
  by functional automata*, Logical Methods in Computer Science 11(3), article 14 (2015),
  https://doi.org/10.2168/LMCS-11(3:14)2015. Numbering of arXiv:1111.0862v4: Section 2
  (quantitative languages, the measures, weighted automata, runs and functionality) and
  Section 5 (the realizability game and problem).
-/

@[expose] public section

namespace Cslib.Automata.FunctionalWeighted

/-- **Measures of a weighted automaton.** The value of a run is the sum, the average or the
ratio of its sequence of weights (Filiot, Gentilini and Raskin, §2). -/
inductive Measure
  /-- **Sum.** The value is the sum of the integer weights. -/
  | sum
  /-- **Average.** The value is the sum of the integer weights divided by their number. -/
  | avg
  /-- **Ratio.** The weights are pairs `(r, c)` of naturals with `c > 0`, and the value is the
  sum of the first components divided by the sum of the second ones. -/
  | ratio
  deriving DecidableEq

/-- **Weights of a measure.** Integers for the sum and the average, and pairs of a natural
reward and a strictly positive natural cost for the ratio. -/
@[reducible]
def Measure.Weight : Measure → Type
  | .sum => ℤ
  | .avg => ℤ
  | .ratio => ℕ × ℕ+

/-- **Value of a weight sequence.** For weights $v_0, \dots, v_n$: $\mathrm{Sum}(v) = \sum_i v_i$,
$\mathrm{Avg}(v) = \mathrm{Sum}(v)/(n+1)$, and for pairs $(r_i, c_i)$ with $c_i > 0$,
$\mathrm{Ratio}(v) = \sum_i r_i / \sum_i c_i$. Filiot, Gentilini and Raskin, §2, define these
values on nonempty sequences; here the empty sequence gets the value `0`, a local convention.
Every accepting run produces a nonempty sequence: a run on the word $\dashv$ alone has one
weight. -/
def Measure.eval : (V : Measure) → {m : ℕ} → (Fin m → V.Weight) → ℚ
  | .sum, _, v => ∑ i, ((v i : ℤ) : ℚ)
  | .avg, m, v => (∑ i, ((v i : ℤ) : ℚ)) / m
  | .ratio, _, v => (∑ i, (((v i : ℕ × ℕ+).1 : ℕ) : ℚ)) / ∑ i, (((v i : ℕ × ℕ+).2 : ℕ) : ℚ)

/-- **Positive ratio denominators.** The total cost of a nonempty sequence of ratio weights is
positive, so the ratio of such a sequence never divides by zero. -/
theorem ratio_cost_pos {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ × ℕ+) :
    0 < ∑ i, (((v i).2 : ℕ) : ℚ) :=
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.sum_pos (fun i _ => by exact_mod_cast (v i).2.pos) Finset.univ_nonempty

/-- **Weighted automaton with a terminal symbol.** Over an alphabet $\Sigma$ containing the
terminal symbol `terminal` ($\dashv$), a tuple $(Q, q_I, F, \delta, \gamma)$: an initial state, a
finite set of final states, a finite transition relation and a weight for each transition.
Every transition leaves a non-final state, and it enters a final state exactly when it reads
$\dashv$: so $\delta = \delta' \cup \delta_\dashv$ with
$\delta' \subseteq (Q \setminus F) \times (\Sigma \setminus \{\dashv\}) \times (Q \setminus F)$ and
$\delta_\dashv \subseteq (Q \setminus F) \times \{\dashv\} \times F$.
Filiot, Gentilini and Raskin, §2, take a finite alphabet and a finite set of states; here
$\Sigma$ and $Q$ are arbitrary types, and only the set of final states and the transition
relation are finite. -/
structure WeightedAutomaton (Sig : Type*) (terminal : Sig) (Q : Type*) (W : Type*) where
  /-- The initial state $q_I$. -/
  init : Q
  /-- The set $F$ of final states. -/
  final : Finset Q
  /-- The transition relation $\delta$, as (source, letter, target) triples. -/
  trans : Finset (Q × Sig × Q)
  /-- The weight function $\gamma$ on transitions. -/
  weight : trans → W
  /-- Every transition leaves a non-final state. -/
  source_not_final : ∀ t ∈ trans, t.1 ∉ final
  /-- A transition enters a final state exactly when it reads the terminal symbol. -/
  target_final_iff : ∀ t ∈ trans, t.2.2 ∈ final ↔ t.2.1 = terminal

/-- **$V$-automaton.** A weighted automaton whose weights are those of the measure $V$:
integers for Sum and Avg, pairs of naturals with positive second component for Ratio. -/
abbrev MeasureAutomaton (V : Measure) (Sig : Type*) (terminal : Sig) (Q : Type*) :=
  WeightedAutomaton Sig terminal Q V.Weight

namespace WeightedAutomaton

variable {Sig : Type*} {terminal : Sig} {Q : Type*} {W : Type*}

/-- **Step of a state sequence.** The triple $(q_i, \sigma_i, q_{i+1})$ read at position $i$ of
the word $w = \sigma_0 \cdots \sigma_n$ along the states $q_0 \cdots q_{n+1}$. -/
def step (w : List Sig) (s : Fin (w.length + 1) → Q) (i : Fin w.length) : Q × Sig × Q :=
  (s i.castSucc, w.get i, s i.succ)

/-- **Accepting run.** A run of $A$ on a nonempty word $w = \sigma_0 \cdots \sigma_n$ is a
sequence of states $q_0 \cdots q_{n+1}$ with $q_0 = q_I$ and
$(q_i, \sigma_i, q_{i+1}) \in \delta$ for every $i$; it is accepting when $q_{n+1} \in F$. The
empty word has no run. -/
def IsAcceptingRun (A : WeightedAutomaton Sig terminal Q W) (w : List Sig)
    (s : Fin (w.length + 1) → Q) : Prop :=
  0 < w.length ∧ s 0 = A.init ∧ (∀ i, step w s i ∈ A.trans) ∧ s (Fin.last _) ∈ A.final

instance [DecidableEq Sig] [DecidableEq Q] (A : WeightedAutomaton Sig terminal Q W)
    (w : List Sig) : DecidablePred (A.IsAcceptingRun w) := fun _ => by
  unfold IsAcceptingRun; infer_instance

/-- **Weights of a run.** The weights
$\gamma(q_0, \sigma_0, q_1) \cdots \gamma(q_n, \sigma_n, q_{n+1})$ of the transitions taken by a
run. -/
def runWeights (A : WeightedAutomaton Sig terminal Q W) (w : List Sig)
    (s : Fin (w.length + 1) → Q) (h : ∀ i, step w s i ∈ A.trans) : Fin w.length → W :=
  fun i => A.weight ⟨step w s i, h i⟩

/-- **Value of an accepting run.** $V$ applied to the sequence of weights of the run. -/
def runValue {V : Measure} (A : MeasureAutomaton V Sig terminal Q) {w : List Sig}
    {s : Fin (w.length + 1) → Q} (h : A.IsAcceptingRun w s) : ℚ :=
  V.eval (A.runWeights w s h.2.2.1)

variable [Fintype Q] [DecidableEq Q] [DecidableEq Sig]

/-- **Values of a word.** The set $\{v \mid (w, v) \in R_A\}$ of the values of the accepting runs
of $A$ on $w$; it is finite, as $Q$ is. -/
def runValues {V : Measure} (A : MeasureAutomaton V Sig terminal Q) (w : List Sig) :
    Finset ℚ :=
  (Finset.univ.filter (A.IsAcceptingRun w)).attach.image fun s =>
    A.runValue (Finset.mem_filter.1 s.2).2

/-- **Quantitative language of an automaton.** $L_A(w) = \max\{v \mid (w, v) \in R_A\}$, with
$\max \emptyset = \bot$, the undefined value, which lies below every rational. Filiot,
Gentilini and Raskin, §2, define it on words $\sigma_0 \cdots \sigma_{n-1} \dashv$ with no
$\dashv$ among the $\sigma_i$; here $w$ ranges over all lists, and the other lists, the empty
word included, have no accepting run and the value $\bot$. -/
def quantLang {V : Measure} (A : MeasureAutomaton V Sig terminal Q) (w : List Sig) :
    WithBot ℚ :=
  (A.runValues w).max

/-- **Functional weighted automaton.** For every word $w$, $|\{v \mid (w, v) \in R_A\}| \le 1$.
Filiot, Gentilini and Raskin, §2, state this for words $\sigma_0 \cdots \sigma_{n-1} \dashv$;
here $w$ ranges over all lists, which adds nothing, as the other lists have no accepting run. -/
def Functional {V : Measure} (A : MeasureAutomaton V Sig terminal Q) : Prop :=
  ∀ w, (A.runValues w).card ≤ 1

variable {V : Measure} (A : MeasureAutomaton V Sig terminal Q)

theorem mem_runValues {w : List Sig} {v : ℚ} :
    v ∈ A.runValues w ↔ ∃ s, ∃ h : A.IsAcceptingRun w s, A.runValue h = v := by
  simp only [runValues, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]

/-- **Functionality, run by run.** An automaton is functional exactly when any two accepting
runs on the same word have the same value. -/
theorem functional_iff : A.Functional ↔
    ∀ (w : List Sig) (s s' : Fin (w.length + 1) → Q) (h : A.IsAcceptingRun w s)
      (h' : A.IsAcceptingRun w s'), A.runValue h = A.runValue h' := by
  simp only [Functional, Finset.card_le_one, mem_runValues]
  constructor
  · intro hA w s s' h h'
    exact hA w _ ⟨s, h, rfl⟩ _ ⟨s', h', rfl⟩
  · rintro hA w _ ⟨s, h, rfl⟩ _ ⟨s', h', rfl⟩
    exact hA w s s' h h'

/-- **Undefined values.** $L_A(w) = \bot$ exactly when $A$ has no accepting run on $w$. -/
theorem quantLang_eq_bot_iff {w : List Sig} :
    A.quantLang w = ⊥ ↔ ∀ s, ¬ A.IsAcceptingRun w s := by
  simp only [quantLang, Finset.max_eq_bot, runValues, Finset.image_eq_empty,
    Finset.attach_eq_empty_iff, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]

/-- **The empty word is undefined.** Runs are taken on nonempty words, so
$L_A(\varepsilon) = \bot$. -/
theorem quantLang_nil : A.quantLang [] = ⊥ :=
  (A.quantLang_eq_bot_iff).2 fun _ h => (Nat.lt_irrefl 0 h.1).elim

/-- **Value of a functional automaton.** If $A$ is functional, then $L_A(w)$ is the value of any
accepting run of $A$ on $w$. -/
theorem quantLang_eq_runValue (hA : A.Functional) {w : List Sig}
    {s : Fin (w.length + 1) → Q} (h : A.IsAcceptingRun w s) :
    A.quantLang w = A.runValue h := by
  have hmem : A.runValue h ∈ A.runValues w := (A.mem_runValues).2 ⟨s, h, rfl⟩
  have hsingle : A.runValues w = {A.runValue h} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨hmem, fun v hv => Finset.card_le_one.1 (hA w) v hv _ hmem⟩
  rw [quantLang, hsingle, Finset.max_singleton]

/-- **Value of a word with an accepting run.** The value of any accepting run on $w$ is at
most $L_A(w)$, so such a word has a defined value. -/
theorem runValue_le_quantLang {w : List Sig} {s : Fin (w.length + 1) → Q}
    (h : A.IsAcceptingRun w s) : (A.runValue h : WithBot ℚ) ≤ A.quantLang w :=
  Finset.le_max ((A.mem_runValues).2 ⟨s, h, rfl⟩)

end WeightedAutomaton

/-- **Terminated words.** Every word with an accepting run lies in
$\Sigma^+_\dashv = (\Sigma \setminus \{\dashv\})^* \dashv$: it is nonempty, its last letter is the
terminal symbol, and no other letter is. -/
theorem WeightedAutomaton.terminated_of_isAcceptingRun {Sig : Type*} {terminal : Sig}
    {Q W : Type*} (A : WeightedAutomaton Sig terminal Q W) {w : List Sig}
    {s : Fin (w.length + 1) → Q} (h : A.IsAcceptingRun w s) :
    0 < w.length ∧ ∀ i : Fin w.length, w.get i = terminal ↔ (i : ℕ) + 1 = w.length := by
  obtain ⟨hlen, -, hstep, hfin⟩ := h
  refine ⟨hlen, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have hfinal : s i.succ ∈ A.final :=
      (A.target_final_iff _ (hstep i)).2 hi
    by_contra hne
    have hlt : (i : ℕ) + 1 < w.length := lt_of_le_of_ne i.isLt hne
    have hsrc := A.source_not_final _ (hstep ⟨(i : ℕ) + 1, hlt⟩)
    apply hsrc
    have : (⟨(i : ℕ) + 1, hlt⟩ : Fin w.length).castSucc = i.succ := Fin.ext rfl
    simpa [step, this] using hfinal
  · have hlast : i.succ = Fin.last w.length := Fin.ext (by simpa using hi)
    have := (A.target_final_iff _ (hstep i)).1
    simpa [step, hlast, hfin] using this

/-- **Realizability arena.** A weighted automaton over the disjoint union
$\Sigma = \Sigma_I \sqcup \Sigma_O$ of the environment's alphabet $\Sigma_I$ and the controller's
alphabet $\Sigma_O$, with the terminal symbol $\dashv \in \Sigma_O$, whose states are split into
the controller's states $Q_O$ and the environment's states $Q_I$, with $F \subseteq Q_I$ and
$\delta \subseteq (Q_O \times \Sigma_O \times Q_I) \cup (Q_I \times \Sigma_I \times Q_O)$
(Filiot, Gentilini and Raskin, §5). The initial state may lie in either part. The source uses
finite alphabets and a finite arena; here the alphabets and the states are arbitrary types, with
finitely many final states and transitions. -/
structure GameAutomaton (SigI SigO : Type*) (stop : SigO) (Q W : Type*) extends
    WeightedAutomaton (SigI ⊕ SigO) (Sum.inr stop) Q W where
  /-- The controller's states $Q_O$; the other states form $Q_I$. -/
  IsOutputState : Q → Prop
  /-- Final states belong to the environment: $F \subseteq Q_I$. -/
  final_input : ∀ q ∈ final, ¬ IsOutputState q
  /-- Transitions go from $Q_O$ on controller letters to $Q_I$, or from $Q_I$ on environment
  letters to $Q_O$. -/
  trans_alternate : ∀ t ∈ trans,
    (IsOutputState t.1 ∧ t.2.1.isRight = true ∧ ¬ IsOutputState t.2.2) ∨
      (¬ IsOutputState t.1 ∧ t.2.1.isLeft = true ∧ IsOutputState t.2.2)

/-- **Controller strategy.** A map $\lambda_O : (\Sigma_I \Sigma_O)^* \Sigma_I \to \Sigma_O$, given
as the list of the rounds played so far and the environment's current letter. -/
abbrev OutputStrategy (SigI SigO : Type*) := List (SigI × SigO) → SigI → SigO

/-- **Environment strategy.** A map $\lambda_I : (\Sigma_I \Sigma_O)^* \to \Sigma_I$, given as the
list of the rounds played so far. -/
abbrev InputStrategy (SigI SigO : Type*) := List (SigI × SigO) → SigI

variable {SigI SigO : Type*}

/-- **Rounds of a play.** The history $(i_0, o_0) \cdots (i_{k-1}, o_{k-1})$ of the first $k$
rounds generated when the environment follows $\lambda_I$ and the controller $\lambda_O$,
ignoring termination: in each round the environment plays
$i_j = \lambda_I(i_0 o_0 \cdots i_{j-1} o_{j-1})$ first, and the controller answers
$o_j = \lambda_O(i_0 o_0 \cdots i_{j-1} o_{j-1} i_j)$. The pairs continue after the controller
plays $\dashv$; the outcome of the play is the prefix through the first stop (`StopsAt`). -/
def rounds (sI : InputStrategy SigI SigO) (sO : OutputStrategy SigI SigO) :
    ℕ → List (SigI × SigO)
  | 0 => []
  | k + 1 => rounds sI sO k ++ [(sI (rounds sI sO k), sO (rounds sI sO k) (sI (rounds sI sO k)))]

/-- **Controller's move in a round.** For the history $h$ of the first $k$ rounds (`rounds`), the
controller's response $\lambda_O(h, \lambda_I(h))$ to $h$ and the environment's current letter
$\lambda_I(h)$. -/
def outputMove (sI : InputStrategy SigI SigO) (sO : OutputStrategy SigI SigO) (k : ℕ) : SigO :=
  sO (rounds sI sO k) (sI (rounds sI sO k))

/-- **Word of a list of rounds.** The word $i_0 o_0 i_1 o_1 \cdots$ over
$\Sigma = \Sigma_I \sqcup \Sigma_O$. -/
def roundsWord (r : List (SigI × SigO)) : List (SigI ⊕ SigO) :=
  r.flatMap fun p => [Sum.inl p.1, Sum.inr p.2]

/-- **Play stopped in a round.** The controller plays $\dashv$ in round $j$ and in no earlier
round, so the play is finite and its outcome is $i_0 o_0 \cdots i_j \dashv$. -/
def StopsAt (stop : SigO) (sI : InputStrategy SigI SigO) (sO : OutputStrategy SigI SigO)
    (j : ℕ) : Prop :=
  outputMove sI sO j = stop ∧ ∀ k < j, outputMove sI sO k ≠ stop

variable {stop : SigO} {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq SigI]
  [DecidableEq SigO]

/-- **Winning controller strategy.** For a threshold $\nu \ge 0$, a controller strategy wins
when, against every environment strategy, the play is finite (the controller plays $\dashv$ in
some round) and its outcome $w$ has $L_A(w) > \nu$; an infinite play, or an outcome of
undefined value, is lost (Filiot, Gentilini and Raskin, §5). -/
def IsWinning {V : Measure} (G : GameAutomaton SigI SigO stop Q V.Weight) (ν : ℚ≥0)
    (sO : OutputStrategy SigI SigO) : Prop :=
  ∀ sI : InputStrategy SigI SigO, ∃ j, StopsAt stop sI sO j ∧
    (((ν : ℚ) : WithBot ℚ) < G.toWeightedAutomaton.quantLang (roundsWord (rounds sI sO (j + 1))))

/-- **Quantitative language realizability.** Given a $V$-automaton $A$ on a realizability arena
and a rational threshold $\nu \ge 0$, there is one controller strategy such that, against every
environment strategy, the play, in which the environment and the controller alternate letters,
the environment first, stops (the controller plays $\dashv$) and its outcome has value $L_A$
strictly above $\nu$. Filiot, Gentilini and Raskin, §5, pose the problem for a weighted automaton
and a threshold $\nu \ge 0$, and prove it undecidable for functional Sum-, Avg- and
Ratio-automata. -/
def Realizable {V : Measure} (G : GameAutomaton SigI SigO stop Q V.Weight) (ν : ℚ≥0) : Prop :=
  ∃ sO, IsWinning G ν sO

end Cslib.Automata.FunctionalWeighted
