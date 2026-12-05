/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.OmegaWord
public import Mathlib.Basic.Countable.Basic

/-!
# Strategy logic

Strategy logic quantifies over strategies separately from assigning them to agents. We define
concurrent game structures, history-dependent strategies, free names, and satisfaction following
Mogavero, Murano, Perelli and Vardi, *Reasoning about strategies: on the satisfiability problem*,
[Section 2](https://arxiv.org/abs/1611.08541v3). A complete agent assignment induces a unique play;
temporal evaluation translates every assigned strategy along the shared track prefix.
-/

@[expose] public section

namespace Cslib.Logic.StrategyLogic

/-- A concurrent game structure with a common action set (Mogavero et al., Definition 2.1).
Every agent chooses one action and the complete action profile determines the next state. -/
structure ConcurrentGame (Atom Agent Action State : Type*) where
  /-- The set of atoms is finite. -/
  finiteAtoms : Finite Atom
  /-- There is at least one atom. -/
  nonemptyAtoms : Nonempty Atom
  /-- There are finitely many agents. -/
  finiteAgents : Finite Agent
  /-- At least one agent participates. -/
  nonemptyAgents : Nonempty Agent
  /-- The common set of actions is countable. -/
  countableActions : Countable Action
  /-- The common set of actions is nonempty. -/
  nonemptyActions : Nonempty Action
  /-- The state space is countable. -/
  countableStates : Countable State
  /-- The designated initial state, which also witnesses nonemptiness of the state space. -/
  initial : State
  /-- The atoms true at each state. -/
  labels : State → Set Atom
  /-- The deterministic simultaneous transition. -/
  step : State → (Agent → Action) → State

namespace ConcurrentGame

variable {Atom Agent Action State : Type*} (G : ConcurrentGame Atom Agent Action State)

/-- A legal, finite, nonempty sequence from `s` through `t`. Extending a track stores only the
existence of a legal action profile: strategies observe states, not the actions leading to them. -/
inductive Track (s : State) : State → Type _ where
  | singleton : Track s s
  | snoc {t u : State} : Track s t → (∃ moves, G.step t moves = u) → Track s u

namespace Track

variable {G} {s t u v : State}

/-- Concatenate two tracks with a shared endpoint, counting the shared state only once. -/
def append (p : G.Track s t) : {u : State} → G.Track t u → G.Track s u
  | _, .singleton => p
  | _, .snoc q edge => .snoc (p.append q) edge

@[simp]
theorem singleton_append (p : G.Track s t) : (Track.singleton : G.Track s s).append p = p := by
  induction p with
  | singleton => rfl
  | snoc p edge ih => simp [append, ih]

@[simp]
theorem append_singleton (p : G.Track s t) : p.append (.singleton : G.Track t t) = p := rfl

theorem append_assoc (p : G.Track s t) (q : G.Track t u) (r : G.Track u v) :
    (p.append q).append r = p.append (q.append r) := by
  induction r with
  | singleton => rfl
  | snoc r edge ih => simp [append, ih]

end Track

variable {G} in
/-- The number of transitions in a track, not counting the starting state. -/
def Track.steps {s : State} : {t : State} → G.Track s t → ℕ
  | _, .singleton => 0
  | _, .snoc p _ => p.steps + 1

/-- A strategy at `s` chooses an action for each legal history beginning at `s`. -/
abbrev Strategy (s : State) := (Σ t, G.Track s t) → Action

/-- The family of strategies followed by all agents at `s`. -/
abbrev Profile (s : State) := Agent → G.Strategy s

variable {G} {s t : State}

/-- Translate a strategy along its given history by prepending that history to each continuation. -/
def Strategy.shift (f : G.Strategy s) (p : G.Track s t) : G.Strategy t :=
  fun ⟨u, q⟩ => f ⟨u, p.append q⟩

@[simp]
theorem Strategy.shift_singleton (f : G.Strategy s) : f.shift .singleton = f := by
  funext ⟨u, q⟩
  simp [Strategy.shift]

/-- The length-`n + 1` prefix of the play determined by a complete profile. At each extension
all agents act on the same track. -/
def playPrefix (p : G.Profile s) : ℕ → Σ t, G.Track s t
  | 0 => ⟨s, .singleton⟩
  | n + 1 =>
    let h := playPrefix p n
    let moves := fun a => p a h
    ⟨G.step h.1 moves, .snoc h.2 ⟨moves, rfl⟩⟩

/-- The state word of the play of a profile, starting at position zero with `s`. -/
def play (p : G.Profile s) : ωSequence State := fun n => (playPrefix p n).1

@[simp]
theorem play_zero (p : G.Profile s) : play p 0 = s := rfl

/-- The successor of each state is determined by the action profile at the entire track so far. -/
theorem play_succ (p : G.Profile s) (n : ℕ) :
    play p (n + 1) = G.step (play p n) (fun a => p a (playPrefix p n)) := rfl

private def prepend (pre : G.Track s t) (q : Σ u, G.Track t u) : Σ u, G.Track s u :=
  ⟨q.1, pre.append q.2⟩

private def advance (h : Σ t, G.Track s t) (moves : Agent → Action) : Σ t, G.Track s t :=
  ⟨G.step h.1 moves, .snoc h.2 ⟨moves, rfl⟩⟩

private theorem prepend_playPrefix (p : G.Profile s) (i j : ℕ) :
    prepend (playPrefix p i).2
      (playPrefix (fun a => (p a).shift (playPrefix p i).2) j) = playPrefix p (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    let h := prepend (playPrefix p i).2 (playPrefix (fun a => (p a).shift (playPrefix p i).2) j)
    change advance h (fun a => p a h) =
      advance (playPrefix p (i + j)) (fun a => p a (playPrefix p (i + j)))
    exact congrArg (fun k => advance k (fun a => p a k)) ih

/-- Translating every strategy at the same play prefix yields exactly the suffix of that play. -/
theorem play_shift (p : G.Profile s) (i : ℕ) :
    play (fun a => (p a).shift (playPrefix p i).2) = (play p).drop i := by
  apply DFunLike.ext
  intro j
  change _ = (playPrefix p (j + i)).1
  rw [Nat.add_comm j i]
  exact congrArg Sigma.fst (prepend_playPrefix p i j)

end ConcurrentGame

/-- Strategy logic with separate agent and variable names. Truth is included as a convenience
for embedding the existing `LTL.Formula` syntax. -/
inductive Formula (Atom Agent Var : Type*) where
  | atom : Atom → Formula Atom Agent Var
  | top : Formula Atom Agent Var
  | not : Formula Atom Agent Var → Formula Atom Agent Var
  | and : Formula Atom Agent Var → Formula Atom Agent Var → Formula Atom Agent Var
  | or : Formula Atom Agent Var → Formula Atom Agent Var → Formula Atom Agent Var
  | next : Formula Atom Agent Var → Formula Atom Agent Var
  | until : Formula Atom Agent Var → Formula Atom Agent Var → Formula Atom Agent Var
  | release : Formula Atom Agent Var → Formula Atom Agent Var → Formula Atom Agent Var
  | someStrategy : Var → Formula Atom Agent Var → Formula Atom Agent Var
  | allStrategies : Var → Formula Atom Agent Var → Formula Atom Agent Var
  | bind : Agent → Var → Formula Atom Agent Var → Formula Atom Agent Var

namespace Formula

variable {Atom Agent Var : Type*}

/-- The embedding of existing LTL formulas in the quantifier- and binding-free fragment. -/
def ofLTL : LTL.Formula Atom → Formula Atom Agent Var
  | .atom a => .atom a
  | .top => .top
  | .not φ => .not (ofLTL φ)
  | .and φ ψ => .and (ofLTL φ) (ofLTL ψ)
  | .next φ => .next (ofLTL φ)
  | .until φ ψ => .until (ofLTL φ) (ofLTL ψ)

end Formula

noncomputable section

variable {Atom Agent Var Action State : Type*}

namespace Formula

open Classical in
/-- Free names according to Mogavero et al., Definition 2.6. Temporal operators require all
agents; a binding adds a free variable only when it supplies a free agent. -/
def free : Formula Atom Agent Var → Set (Agent ⊕ Var)
  | .atom _ | .top => ∅
  | .not φ => free φ
  | .and φ ψ | .or φ ψ => free φ ∪ free ψ
  | .next φ => Set.range Sum.inl ∪ free φ
  | .until φ ψ | .release φ ψ => Set.range Sum.inl ∪ (free φ ∪ free ψ)
  | .someStrategy x φ | .allStrategies x φ => free φ \ {Sum.inr x}
  | .bind a x φ => if Sum.inl a ∈ free φ then insert (Sum.inr x) (free φ \ {Sum.inl a}) else free φ

/-- A sentence has no free agents or strategy variables. -/
def IsSentence (φ : Formula Atom Agent Var) : Prop := φ.free = ∅

end Formula

variable {G : ConcurrentGame Atom Agent Action State} {s t : State}

/-- A partial assignment of strategies at `s` to agents and variables. -/
abbrev Assignment (G : ConcurrentGame Atom Agent Action State) (s : State) (Var : Type*) :=
  (Agent ⊕ Var) → Option (G.Strategy s)

namespace Assignment

/-- The empty assignment sends no name to a strategy. -/
def empty : Assignment G s Var := fun _ => none

open Classical in
/-- Assign the strategy `f` to the specified name, leaving every other name unchanged. -/
def set (χ : Assignment G s Var) (k : Agent ⊕ Var) (f : G.Strategy s) : Assignment G s Var :=
  fun l => if l = k then some f else χ l

@[simp]
theorem set_self (χ : Assignment G s Var) (k : Agent ⊕ Var) (f : G.Strategy s) :
    χ.set k f k = some f := by simp [set]

/-- The assignment binds every agent `a` to the strategy `p a`. It imposes no condition on
strategy-variable bindings. -/
def HasProfile (χ : Assignment G s Var) (p : G.Profile s) : Prop :=
  ∀ a, χ (.inl a) = some (p a)

/-- An assignment determines at most one complete profile. -/
theorem profile_unique {χ : Assignment G s Var} {p q : G.Profile s}
    (hp : χ.HasProfile p) (hq : χ.HasProfile q) : p = q := by
  funext a
  exact Option.some.inj ((hp a).symm.trans (hq a))

/-- Translate all assigned strategies, including those stored in variables, after a history. -/
def shift (χ : Assignment G s Var) (p : G.Track s t) : Assignment G t Var :=
  fun k => (χ k).map (·.shift p)

@[simp]
theorem shift_singleton (χ : Assignment G s Var) : χ.shift .singleton = χ := by
  funext k
  cases h : χ k <;> simp [shift, h]

/-- Shifting a complete assignment shifts its unique profile pointwise. -/
theorem hasProfile_shift {χ : Assignment G s Var} {p : G.Profile s} (hp : χ.HasProfile p)
    (h : G.Track s t) : (χ.shift h).HasProfile (fun a => (p a).shift h) := by
  intro a
  simp [shift, hp a]

/-- An existential evaluation over the assigned profile tests its unique witness. -/
theorem exists_profile_iff {χ : Assignment G s Var} {p : G.Profile s} (hp : χ.HasProfile p)
    {P : G.Profile s → Prop} : (∃ q, χ.HasProfile q ∧ P q) ↔ P p := by
  constructor
  · rintro ⟨q, hq, h⟩
    rwa [profile_unique hq hp] at h
  · exact fun h => ⟨p, hp, h⟩

/-- `χ` is defined for every name in the set `names`. -/
def Covers (χ : Assignment G s Var) (names : Set (Agent ⊕ Var)) : Prop :=
  ∀ k ∈ names, ∃ f, χ k = some f

end Assignment

namespace Formula

open Classical in
/-- Recursive evaluation. Temporal cases follow the unique profile assigned to all agents;
quantification changes only a variable, and binding to a free agent reads that variable. A binder
for an agent that the body does not use is vacuous. Use `Satisfies` to require the free names of
the formula to be defined. -/
def eval : Formula Atom Agent Var → {s : State} → Assignment G s Var → Prop
  | .atom a, s, _ => a ∈ G.labels s
  | .top, _, _ => True
  | .not φ, _, χ => ¬ eval φ χ
  | .and φ ψ, _, χ => eval φ χ ∧ eval ψ χ
  | .or φ ψ, _, χ => eval φ χ ∨ eval ψ χ
  | .next φ, _, χ => ∃ p, χ.HasProfile p ∧ eval φ (χ.shift (ConcurrentGame.playPrefix p 1).2)
  | .until φ ψ, _, χ =>
    ∃ p, χ.HasProfile p ∧ ∃ i, eval ψ (χ.shift (ConcurrentGame.playPrefix p i).2) ∧
      ∀ j < i, eval φ (χ.shift (ConcurrentGame.playPrefix p j).2)
  | .release φ ψ, _, χ =>
    ∃ p, χ.HasProfile p ∧ ∀ i, eval ψ (χ.shift (ConcurrentGame.playPrefix p i).2) ∨
      ∃ j < i, eval φ (χ.shift (ConcurrentGame.playPrefix p j).2)
  | .someStrategy x φ, _, χ => ∃ f, eval φ (χ.set (.inr x) f)
  | .allStrategies x φ, _, χ => ∀ f, eval φ (χ.set (.inr x) f)
  | .bind a x φ, _, χ =>
    if Sum.inl a ∈ φ.free then ∃ f, χ (.inr x) = some f ∧ eval φ (χ.set (.inl a) f)
    else eval φ χ

/-- With a complete assignment, the embedded LTL fragment evaluates on the word of the unique
play. This is the existing CSLib ω-word semantics with the game's state labels as valuation. -/
theorem eval_ofLTL (φ : LTL.Formula Atom) (χ : Assignment G s Var) (p : G.Profile s)
    (hp : χ.HasProfile p) :
    (ofLTL φ).eval χ ↔
      LTL.Word.Satisfies (fun u a => a ∈ G.labels u) (ConcurrentGame.play p) φ := by
  induction φ generalizing s with
  | atom a => rfl
  | top => rfl
  | not φ ih => exact not_congr (ih χ p hp)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ χ p hp) (ihψ χ p hp)
  | next φ ih =>
    simp only [ofLTL, eval, LTL.Word.Satisfies, Assignment.exists_profile_iff hp]
    rw [ih _ _ (Assignment.hasProfile_shift hp _), ConcurrentGame.play_shift]
    exact LTL.Word.satisfies_drop.trans LTL.Word.satisfies_tail.symm
  | «until» φ ψ ihφ ihψ =>
    have hφ (j : ℕ) : (ofLTL φ).eval (χ.shift (ConcurrentGame.playPrefix p j).2) ↔
        LTL.Word.Satisfies (fun u a => a ∈ G.labels u) ((ConcurrentGame.play p).drop j) φ := by
      rw [ihφ _ _ (Assignment.hasProfile_shift hp _), ConcurrentGame.play_shift]
    have hψ (i : ℕ) : (ofLTL ψ).eval (χ.shift (ConcurrentGame.playPrefix p i).2) ↔
        LTL.Word.Satisfies (fun u a => a ∈ G.labels u) ((ConcurrentGame.play p).drop i) ψ := by
      rw [ihψ _ _ (Assignment.hasProfile_shift hp _), ConcurrentGame.play_shift]
    simp only [ofLTL, eval, LTL.Word.Satisfies, Assignment.exists_profile_iff hp, hφ, hψ]

/-- Satisfaction on a concurrent game at the current state under an assignment of all the free
names of the formula (Mogavero et al., Definition 2.14). -/
def Satisfies (φ : Formula Atom Agent Var) (χ : Assignment G s Var) : Prop :=
  χ.Covers φ.free ∧ φ.eval χ

/-- An embedded LTL formula can require agent strategies, but not strategy variables. -/
theorem free_ofLTL_subset (φ : LTL.Formula Atom) :
    (ofLTL (Agent := Agent) (Var := Var) φ).free ⊆ Set.range Sum.inl := by
  induction φ with
  | atom _ | top => exact Set.empty_subset _
  | not _ ih => exact ih
  | and _ _ ihφ ihψ => exact Set.union_subset ihφ ihψ
  | next _ ih => exact Set.union_subset (fun _ h => h) ih
  | «until» _ _ ihφ ihψ => exact Set.union_subset (fun _ h => h) (Set.union_subset ihφ ihψ)

/-- Under a complete assignment, satisfaction of embedded LTL agrees with CSLib's satisfaction on
its unique play word. -/
theorem satisfies_ofLTL (φ : LTL.Formula Atom) (χ : Assignment G s Var) (p : G.Profile s)
    (hp : χ.HasProfile p) :
    (ofLTL φ).Satisfies χ ↔
      LTL.Word.Satisfies (fun u a => a ∈ G.labels u) (ConcurrentGame.play p) φ := by
  rw [Satisfies, eval_ofLTL φ χ p hp]
  refine and_iff_right ?_
  rintro k hk
  obtain ⟨a, rfl⟩ := free_ofLTL_subset φ hk
  exact ⟨p a, hp a⟩

/-- Truth of a sentence at the initial state, relative to the empty assignment. -/
def TrueIn (φ : Formula Atom Agent Var) (G : ConcurrentGame Atom Agent Action State) : Prop :=
  φ.IsSentence ∧ φ.Satisfies (Assignment.empty : Assignment G G.initial Var)

universe u v

/-- Satisfiability in a model with action and state spaces in the prescribed universes. -/
def IsSatisfiable (φ : Formula Atom Agent Var) : Prop :=
  ∃ (Action : Type u) (State : Type v) (G : ConcurrentGame Atom Agent Action State), φ.TrueIn G

/-- Satisfiability restricted to models with finitely many actions and states. -/
def IsFinitelySatisfiable (φ : Formula Atom Agent Var) : Prop :=
  ∃ (Action : Type u) (State : Type v) (G : ConcurrentGame Atom Agent Action State),
    Finite Action ∧ Finite State ∧ φ.TrueIn G

end Formula

end

end Cslib.Logic.StrategyLogic
