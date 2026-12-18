/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation

/-!
# One-way reversal-bounded counter machines

A one-way $k$-counter machine reads its input once from left to right, followed by a right
end-marker, and keeps $k$ counters holding natural numbers. Each transition reads the symbol under
the input head and whether each counter is zero; it moves to a new state, keeps the input head in
place or moves it one cell to the right, and adds $-1$, $0$ or $+1$ to each counter, never
decrementing a counter that is zero. A word is accepted when, from the initial state with all
counters zero, the machine can reach an accepting state with only the end-marker left to read. A
machine is $l$-reversal-bounded when, in every accepting computation, each counter alternates
between increasing and decreasing at most $l$ times. These machines define the language classes
$\mathrm{NCM}(k, l)$, $\mathrm{DCM}(k, l)$, $\mathrm{NCM}$, $\mathrm{DCM}$ and $\mathrm{NCA}$.

## Main definitions

* `Cslib.Automata.OneWayCounterMachine`: one-way $k$-counter machines, with their head moves
  `OneWayCounterMachine.Move`.
* `OneWayCounterMachine.Config`, `OneWayCounterMachine.Step`: configurations and the one-step
  relation.
* `OneWayCounterMachine.instAcceptor`: acceptance, and so the language $L(M)$ of a machine as an
  `Acceptor`.
* `OneWayCounterMachine.IsAcceptingComputation`: accepting computations, as lists of
  configurations.
* `Cslib.Automata.reversalCount`: the number of switches between increasing and decreasing in a
  finite sequence.
* `OneWayCounterMachine.IsDeterministic`, `OneWayCounterMachine.IsReversalBounded`,
  `OneWayCounterMachine.IsRealTime`: deterministic, $l$-reversal-bounded and real-time machines.
* `Cslib.Automata.NCM`, `Cslib.Automata.DCM`, `Cslib.Automata.NCMUnion`,
  `Cslib.Automata.DCMUnion`, `Cslib.Automata.NCA`: the language classes.

## Implementation notes

The right end-marker is `none : Option α`, and the input letter `a` is `some a`. The zero test of
a counter is the boolean `false` when the counter is zero and `true` otherwise, that is, the value
$\pi(c) \in \{0, 1\}$ of the source with `false` for $0$. The machine allows arbitrary types of
states and input letters; the language classes take a finite type of states.

`OneWayCounterMachine.accepts_iff_exists_isAcceptingComputation` says that acceptance is the
existence of an accepting computation.

## References

* [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
  Languages* (§2)][eremondi2019density]
-/

@[expose] public section

namespace Cslib.Automata

/-- **Head moves of a one-way counter machine.** A transition of a one-way counter machine either
keeps the input head on its cell, the move $\mathrm{S}$ (stay), or moves it one cell to the right,
the move $\mathrm{R}$ (right).

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
inductive OneWayCounterMachine.Move where
  /-- Keep the input head on its cell. -/
  | stay
  /-- Move the input head one cell to the right. -/
  | right
  deriving DecidableEq

/-- **One-way counter machine.** A one-way $k$-counter machine $M$, for a natural number $k$, over
an input alphabet $\alpha$ and with states in $Q$, consists of an initial state $q_0 \in Q$, a set
$F \subseteq Q$ of accepting states and a transition relation $\delta$. A tape symbol is a letter
of $\alpha$ or the right end-marker $\lhd$. For a state $q$, a tape symbol $a$ and a zero-test
vector $z = (z_1, \dots, z_k) \in \{0, 1\}^k$, where $z_i = 0$ says that counter $i$ is zero, the
set $\delta(q, a, z)$ consists of triples $(p, d, e)$ of a next state $p \in Q$, a head move
$d \in \{\mathrm{S}, \mathrm{R}\}$ (stay or move right) and an increment vector
$e = (e_1, \dots, e_k) \in \{-1, 0, +1\}^k$. No transition decrements a counter that is zero: if
$(p, d, e) \in \delta(q, a, z)$ and $z_i = 0$, then $e_i \ge 0$. Here $Q$ and $\alpha$ are
arbitrary types.

Source: introduced here, for the one-way $k$-counter machines
$M = (k, Q, \Sigma, \lhd, \delta, q_0, F)$ of [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the
Density of Context-Free and Counter Languages* (§2, p. 4)][eremondi2019density], which are defined
there with a finite set $Q$ of states and a finite input alphabet $\Sigma$. -/
structure OneWayCounterMachine (k : ℕ) (Q α : Type*) where
  /-- The transition relation: `trans q a z` is the set of moves from the state `q` reading the
  tape symbol `a` (`none` is the end-marker) when the zero-test vector of the counters is `z`
  (`z i = false` when counter `i` is zero). A move is a next state, a head move and an increment
  for each counter. -/
  trans : Q → Option α → (Fin k → Bool) → Set (Q × OneWayCounterMachine.Move × (Fin k → SignType))
  /-- The initial state. -/
  init : Q
  /-- The accepting states. -/
  accept : Set Q
  /-- No transition decrements a counter whose zero test reads zero. -/
  nonneg_of_zero : ∀ ⦃q : Q⦄ ⦃a : Option α⦄ ⦃z : Fin k → Bool⦄ ⦃p : Q⦄
    ⦃d : OneWayCounterMachine.Move⦄ ⦃e : Fin k → SignType⦄,
    (p, d, e) ∈ trans q a z → ∀ i, z i = false → 0 ≤ e i

namespace OneWayCounterMachine

variable {k : ℕ} {Q α : Type*}

/-- **Configuration of a one-way counter machine.** A configuration of a one-way $k$-counter
machine with states in $Q$ over the input alphabet $\alpha$ consists of a state $q \in Q$, the part
of the tape still to be read, a finite list of tape symbols (each a letter of $\alpha$ or the right
end-marker $\lhd$) whose first symbol is under the input head, and the counter values
$c_1, \dots, c_k \in \mathbb{N}$.

Source: introduced here, for the configurations of [J. Eremondi, O. H. Ibarra and I. McQuillan,
*On the Density of Context-Free and Counter Languages* (§2, p. 4)][eremondi2019density], which are
written there as $(q, w \lhd, c_1, \dots, c_k)$ with $w$ the input still to be read. -/
structure Config (k : ℕ) (Q α : Type*) where
  /-- The current state. -/
  state : Q
  /-- The tape still to be read, starting with the symbol under the input head. -/
  tape : List (Option α)
  /-- The counter values. -/
  counters : Fin k → ℕ

/-- **One step of a one-way counter machine.** Let $M$ be a one-way $k$-counter machine with
transition relation $\delta$. Write a configuration as $(q, u, c)$: the state $q$, the list $u$ of
tape symbols still to be read and the counter values $c = (c_1, \dots, c_k)$. A configuration
$(q, a t, c)$, with the tape symbol $a$ under the input head followed by the list $t$, steps to
$(p, t', c')$ when $(p, d, e) \in \delta(q, a, z)$ for the zero-test vector $z$ with $z_i = 0$ if
$c_i = 0$ and $z_i = 1$ otherwise, where $t' = a t$ if $d = \mathrm{S}$ and $t' = t$ if
$d = \mathrm{R}$, and $c'_i = c_i + e_i$ for every counter $i$. There are no other steps; in
particular a configuration with no tape left has none.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
inductive Step (M : OneWayCounterMachine k Q α) : Config k Q α → Config k Q α → Prop
  /-- A step that keeps the input head in place. -/
  | stay {q p : Q} {a : Option α} {t : List (Option α)} {c c' : Fin k → ℕ}
      {e : Fin k → SignType} (h : (p, Move.stay, e) ∈ M.trans q a fun i => decide (c i ≠ 0))
      (hc : ∀ i, (c' i : ℤ) = c i + e i) :
      Step M ⟨q, a :: t, c⟩ ⟨p, a :: t, c'⟩
  /-- A step that moves the input head one cell to the right. -/
  | right {q p : Q} {a : Option α} {t : List (Option α)} {c c' : Fin k → ℕ}
      {e : Fin k → SignType} (h : (p, Move.right, e) ∈ M.trans q a fun i => decide (c i ≠ 0))
      (hc : ∀ i, (c' i : ℤ) = c i + e i) :
      Step M ⟨q, a :: t, c⟩ ⟨p, t, c'⟩

/-- **Language of a one-way counter machine.** A one-way $k$-counter machine $M$ with initial state
$q_0$ and accepting states $F$ accepts a word $w = a_1 \cdots a_n$ over $\alpha$ when, from the
configuration $(q_0, a_1 \cdots a_n \lhd, 0, \dots, 0)$, which has the input followed by the right
end-marker $\lhd$ left to read and all counters zero, it can reach in zero or more steps a
configuration $(q, \lhd, c_1, \dots, c_k)$ with $q \in F$: an accepting state with only the
end-marker left to read and any counter values. The language $L(M)$ of $M$ is the set of the words
it accepts.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
instance instAcceptor : Acceptor (OneWayCounterMachine k Q α) α where
  Accepts M w := ∃ c : Config k Q α,
    Relation.ReflTransGen M.Step ⟨M.init, w.map some ++ [none], fun _ => 0⟩ c ∧
      c.state ∈ M.accept ∧ c.tape = [none]

/-- **Accepting computation of a one-way counter machine.** Let $M$ be a one-way $k$-counter
machine with initial state $q_0$ and accepting states $F$, and let $w$ be a word over $\alpha$. An
accepting computation of $M$ on $w$ is a nonempty finite list of configurations
$C_0, C_1, \dots, C_n$ ($n \ge 0$) such that $C_0 = (q_0, w \lhd, 0, \dots, 0)$ is the
configuration with the input $w$ followed by the right end-marker $\lhd$ left to read and all
counters zero, each $C_j$ steps to $C_{j + 1}$, and $C_n = (q, \lhd, c_1, \dots, c_k)$ for some
$q \in F$ and some counter values $c_1, \dots, c_k$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsAcceptingComputation (M : OneWayCounterMachine k Q α) (w : List α)
    (cs : List (Config k Q α)) : Prop :=
  cs.head? = some ⟨M.init, w.map some ++ [none], fun _ => 0⟩ ∧ cs.IsChain M.Step ∧
    ∃ c ∈ cs.getLast?, c.state ∈ M.accept ∧ c.tape = [none]

-- Acceptance is the existence of an accepting computation.
theorem accepts_iff_exists_isAcceptingComputation {M : OneWayCounterMachine k Q α}
    {w : List α} : Acceptor.Accepts M w ↔ ∃ cs, M.IsAcceptingComputation w cs := by
  constructor
  · rintro ⟨c, hc, hacc, htape⟩
    obtain ⟨l, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hc
    refine ⟨_ :: l, rfl, hchain, c, ?_, hacc, htape⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  · rintro ⟨cs, hhead, hchain, c, hc, hacc, htape⟩
    cases cs with
    | nil => simp at hhead
    | cons c₀ l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨c, List.relationReflTransGen_of_exists_isChain_cons l hchain ?_, hacc, htape⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hc
      exact Option.some.inj hc

end OneWayCounterMachine

/-- **Reversal count of a finite sequence.** For a finite sequence $v_0, v_1, \dots, v_n$ in a
linearly ordered set (possibly empty), list in order the directions $s_1, \dots, s_m$ of its strict
changes: each index $j < n$ with $v_j < v_{j+1}$ gives an increase and each index with
$v_j > v_{j+1}$ a decrease, while the indices with $v_j = v_{j+1}$ give nothing. The reversal count
is the number of indices $i < m$ with $s_i \ne s_{i+1}$, that is, the number of times the sequence
switches between increasing and decreasing; it is $0$ when there are fewer than two strict
changes.

Source: introduced here, for the alternations of a counter between increasing and decreasing in
[J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter Languages*
(§2, p. 4)][eremondi2019density]. -/
def reversalCount {β : Type*} [LinearOrder β] (v : List β) : ℕ :=
  let s : List Bool := (v.zip v.tail).filterMap fun p =>
    if p.1 = p.2 then none else some (decide (p.1 < p.2))
  ((s.zip s.tail).filter fun p => p.1 != p.2).length

section reversalCount

variable {β : Type*} [LinearOrder β]

-- The directions of the strict changes of a list: `true` for an increase, `false` for a decrease.
private def changeDirs (v : List β) : List Bool :=
  (v.zip v.tail).filterMap fun p => if p.1 = p.2 then none else some (decide (p.1 < p.2))

-- The number of adjacent pairs of distinct entries in a list of booleans.
private def switches (s : List Bool) : ℕ :=
  ((s.zip s.tail).filter fun p => p.1 != p.2).length

private theorem reversalCount_eq_switches (v : List β) :
    reversalCount v = switches (changeDirs v) := rfl

private theorem changeDirs_nil : changeDirs ([] : List β) = [] := rfl

private theorem changeDirs_singleton (a : β) : changeDirs [a] = [] := rfl

private theorem changeDirs_cons_cons (a b : β) (t : List β) :
    changeDirs (a :: b :: t) =
      (if a = b then [] else [decide (a < b)]) ++ changeDirs (b :: t) := by
  simp only [changeDirs, List.tail_cons, List.zip_cons_cons, List.filterMap_cons]
  split_ifs <;> simp

private theorem changeDirs_cons (a : β) (l : List β) :
    changeDirs (a :: l) =
      (match l.head? with
        | none => []
        | some b => if a = b then [] else [decide (a < b)]) ++ changeDirs l := by
  cases l with
  | nil => rfl
  | cons b t => exact changeDirs_cons_cons a b t

private theorem changeDirs_append_cons (u : List β) (b : β) (w : List β) :
    changeDirs (u ++ b :: w) = changeDirs (u ++ [b]) ++ changeDirs (b :: w) := by
  induction u with
  | nil => simp [changeDirs_singleton]
  | cons a u ih =>
    have hhead : (u ++ b :: w).head? = (u ++ [b]).head? := by cases u <;> rfl
    rw [List.cons_append, List.cons_append, changeDirs_cons, changeDirs_cons, hhead, ih,
      List.append_assoc]

private theorem switches_cons (x : Bool) (l : List Bool) :
    switches (x :: l) =
      (match l.head? with
        | none => 0
        | some y => if x = y then 0 else 1) + switches l := by
  cases l with
  | nil => rfl
  | cons y t =>
    simp only [switches, List.tail_cons, List.zip_cons_cons, List.filter_cons, List.head?_cons]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Nat.add_comm]

private theorem switches_append_le (s t : List Bool) :
    switches (s ++ t) ≤ switches s + switches t + 1 := by
  induction s with
  | nil => simp [switches]
  | cons x s ih =>
    rw [List.cons_append, switches_cons, switches_cons]
    cases s with
    | nil =>
      have : (match t.head? with
          | none => 0
          | some y => if x = y then 0 else 1) ≤ 1 := by
        split
        · omega
        · split <;> omega
      simp only [List.nil_append, List.head?_nil] at ih ⊢
      simp only [switches] at ih ⊢
      omega
    | cons y s =>
      simp only [List.cons_append, List.head?_cons] at ih ⊢
      omega

private theorem switches_eq_zero_of_forall_eq (s : List Bool) (b : Bool)
    (h : ∀ x ∈ s, x = b) : switches s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [switches_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    cases s with
    | nil => rfl
    | cons y s =>
      simp [h x List.mem_cons_self, h y (List.mem_cons_of_mem _ List.mem_cons_self)]

private theorem forall_changeDirs_of_isChain_le {v : List β} (h : v.IsChain (· ≤ ·)) :
    ∀ x ∈ changeDirs v, x = true := by
  induction v with
  | nil => simp [changeDirs_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [changeDirs_singleton]
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      rw [changeDirs_cons_cons]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with hab
        · simp at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact decide_eq_true (lt_of_le_of_ne h.1 hab)
      · exact ih h.2 x hx

private theorem forall_changeDirs_of_isChain_ge {v : List β} (h : v.IsChain (· ≥ ·)) :
    ∀ x ∈ changeDirs v, x = false := by
  induction v with
  | nil => simp [changeDirs_nil]
  | cons a t ih =>
    cases t with
    | nil => simp [changeDirs_singleton]
    | cons b t =>
      rw [List.isChain_cons_cons] at h
      rw [changeDirs_cons_cons]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · split_ifs at hx with hab
        · simp at hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact decide_eq_false (not_lt.2 h.1)
      · exact ih h.2 x hx

-- A sequence that never decreases switches direction zero times.
theorem reversalCount_eq_zero_of_isChain_le {v : List β} (h : v.IsChain (· ≤ ·)) :
    reversalCount v = 0 := by
  rw [reversalCount_eq_switches]
  exact switches_eq_zero_of_forall_eq _ true (forall_changeDirs_of_isChain_le h)

-- A sequence that never increases switches direction zero times.
theorem reversalCount_eq_zero_of_isChain_ge {v : List β} (h : v.IsChain (· ≥ ·)) :
    reversalCount v = 0 := by
  rw [reversalCount_eq_switches]
  exact switches_eq_zero_of_forall_eq _ false (forall_changeDirs_of_isChain_ge h)

-- Cutting a sequence at one of its entries, and keeping that entry in both parts, loses at most
-- one switch.
theorem reversalCount_append_cons_le (u : List β) (b : β) (w : List β) :
    reversalCount (u ++ b :: w) ≤ reversalCount (u ++ [b]) + reversalCount (b :: w) + 1 := by
  rw [reversalCount_eq_switches, reversalCount_eq_switches, reversalCount_eq_switches,
    changeDirs_append_cons u b w]
  exact switches_append_le _ _

-- A sequence that first never decreases and then never increases has reversal count at most one.
theorem reversalCount_le_one_of_isChain {u : List β} {b : β} {w : List β}
    (hu : (u ++ [b]).IsChain (· ≤ ·)) (hw : (b :: w).IsChain (· ≥ ·)) :
    reversalCount (u ++ b :: w) ≤ 1 := by
  have := reversalCount_append_cons_le u b w
  rw [reversalCount_eq_zero_of_isChain_le hu, reversalCount_eq_zero_of_isChain_ge hw] at this
  omega

end reversalCount

namespace OneWayCounterMachine

variable {k : ℕ} {Q α : Type*}

/-- **Reversal-bounded counter machine.** For a natural number $l$, a one-way $k$-counter machine
$M$ is $l$-reversal-bounded when, in every accepting computation $C_0, \dots, C_n$ of $M$ on every
input word, the value of each counter alternates between increasing and decreasing at most $l$
times: for each counter $i$, the sequence of its values in $C_0, \dots, C_n$ has at most $l$
switches between increasing and decreasing (its reversal count), where steps that leave the counter
unchanged are ignored. Computations that do not accept are not constrained.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsReversalBounded (M : OneWayCounterMachine k Q α) (l : ℕ) : Prop :=
  ∀ (w : List α) (cs : List (Config k Q α)), M.IsAcceptingComputation w cs →
    ∀ i, reversalCount (cs.map fun c => c.counters i) ≤ l

/-- **Deterministic counter machine.** A one-way $k$-counter machine is deterministic when its
transition relation $\delta$ is a partial function: for every state $q$, tape symbol $a$ and
zero-test vector $z \in \{0, 1\}^k$, the set $\delta(q, a, z)$ has at most one element.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density]. -/
def IsDeterministic (M : OneWayCounterMachine k Q α) : Prop :=
  ∀ q a z, (M.trans q a z).Subsingleton

/-- **Real-time counter machine.** A one-way $k$-counter machine with transition relation $\delta$
is real-time when every transition moves the input head right: whenever
$(p, d, e) \in \delta(q, a, z)$, the head move $d$ is $\mathrm{R}$.

Source: introduced here. -/
def IsRealTime (M : OneWayCounterMachine k Q α) : Prop :=
  ∀ ⦃q a z p d e⦄, (p, d, e) ∈ M.trans q a z → d = Move.right

end OneWayCounterMachine

/-- **The class $\mathrm{NCM}(k, l)$.** For natural numbers $k$ and $l$ and an input alphabet
$\alpha$, $\mathrm{NCM}(k, l)$ is the set of the languages $L(M)$ over $\alpha$ of the
$l$-reversal-bounded one-way $k$-counter machines $M$ with a finite set of states, where $L(M)$ is
the set of the words that $M$ accepts. The machines may be nondeterministic.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], for a finite input alphabet. -/
def NCM (α : Type*) (k l : ℕ) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine k Q α),
    M.IsReversalBounded l ∧ Acceptor.language M = L}

/-- **The class $\mathrm{DCM}(k, l)$.** For natural numbers $k$ and $l$ and an input alphabet
$\alpha$, $\mathrm{DCM}(k, l)$ is the set of the languages $L(M)$ over $\alpha$ of the
deterministic $l$-reversal-bounded one-way $k$-counter machines $M$ with a finite set of states,
where $L(M)$ is the set of the words that $M$ accepts and a deterministic machine has at most one
transition for each state, tape symbol and zero-test vector.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], for a finite input alphabet. -/
def DCM (α : Type*) (k l : ℕ) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine k Q α),
    M.IsDeterministic ∧ M.IsReversalBounded l ∧ Acceptor.language M = L}

/-- **The class $\mathrm{NCM}$.** For an input alphabet $\alpha$, $\mathrm{NCM}$ is the union of the
classes $\mathrm{NCM}(k, l)$ over all natural numbers $k$ and $l$: the languages over $\alpha$
accepted by some $l$-reversal-bounded one-way $k$-counter machine with a finite set of states, for
some $k$ and $l$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], for a finite input alphabet. -/
def NCMUnion (α : Type*) : Set (Language α) :=
  ⋃ (k : ℕ) (l : ℕ), NCM α k l

/-- **The class $\mathrm{DCM}$.** For an input alphabet $\alpha$, $\mathrm{DCM}$ is the union of the
classes $\mathrm{DCM}(k, l)$ over all natural numbers $k$ and $l$: the languages over $\alpha$
accepted by some deterministic $l$-reversal-bounded one-way $k$-counter machine with a finite set
of states, for some $k$ and $l$.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], for a finite input alphabet. -/
def DCMUnion (α : Type*) : Set (Language α) :=
  ⋃ (k : ℕ) (l : ℕ), DCM α k l

/-- **The class $\mathrm{NCA}$.** For an input alphabet $\alpha$, $\mathrm{NCA}$ is the set of the
languages $L(M)$ over $\alpha$ of the one-way $1$-counter machines $M$ with a finite set of states,
with no bound on the reversals of the counter, where $L(M)$ is the set of the words that $M$
accepts. The machines may be nondeterministic.

Source: [J. Eremondi, O. H. Ibarra and I. McQuillan, *On the Density of Context-Free and Counter
Languages* (§2, p. 4)][eremondi2019density], for a finite input alphabet. -/
def NCA (α : Type*) : Set (Language α) :=
  {L | ∃ (Q : Type) (_ : Finite Q) (M : OneWayCounterMachine 1 Q α), Acceptor.language M = L}

end Cslib.Automata
