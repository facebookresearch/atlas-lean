/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.EpsilonNFA
import Mathlib.Data.List.ReduceOption

/-! # Accepting traces for the optional-zero pattern -/

@[expose] public section

namespace OptionalGap

local notation "Edge" => Option Bool × Fin 4
local notation "Trace" => List (Option Bool × Fin 4)

/-- **Transitions for an optional zero between two ones.**
States are numbered zero through three. The initial state can skip any bit or choose a one;
state one then advances on zero or silently; state two requires one; the final state skips
any remaining bits. Each edge records its label and destination, with no label for a silent edge.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, state diagram on p. 35. We number its four states from zero and retain
each individual edge to distinguish the computations merged by set-valued evaluation. -/
def edges (q : Fin 4) : List Edge :=
  if q = 0 then [(some false,0),(some true,0),(some true,1)] else
  if q = 1 then [(none,2),(some false,2)] else
  if q = 2 then [(some true,3)] else [(some false,3),(some true,3)]

/-- **Four-state binary automaton with a silent or consuming middle edge.**
Use the optional-zero transition table with initial state zero and sole accepting state three.
Acceptance consumes the entire binary input, while a silent move consumes no symbol.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, pp. 35–37, supplies the machine and characterizes its language. This
is a native epsilon-NFA on finite state indices with the same edges. -/
def machine : εNFA Bool (Fin 4) where
  step q c := {t | (c,t) ∈ edges q}
  start := {0}
  accept := {3}

private def valid (q : Fin 4) : Trace → Prop
  | [] => q = 3
  | e :: p => e ∈ edges q ∧ valid e.2 p

private abbrev readBits (p : Trace) := (p.map Prod.fst).reduceOption

/-- **Enumerate completed traces through a given step budget.**
From state $q$ enumerate all labelled edge traces ending in state three using at most $k$
edges, including a silent edge as a step. A trace may stop at three without using the entire
budget. No rejecting or unfinished branch is counted.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, computation tree on p. 36 and accepting branches on p. 37. This
bounded enumeration of completed traces is defined here for arbitrary inputs. -/
def routes : ℕ → Fin 4 → List Trace
  | 0, q => if q = 3 then [[]] else []
  | k+1, q => (if q = 3 then [[]] else []) ++
      (edges q).flatMap fun e => (routes k e.2).map (e :: ·)

private theorem mem_routes (k : ℕ) (q : Fin 4) (p : Trace) :
    p ∈ routes k q ↔ valid q p ∧ p.length ≤ k := by
  induction k generalizing q p with
  | zero => cases p <;> by_cases h : q = 3 <;> simp [routes, valid, h]
  | succ k ih =>
    cases p with
    | nil => by_cases h : q = 3 <;> simp [routes, valid, h]
    | cons e p =>
      rcases e with ⟨c,t⟩
      by_cases h : q = 3 <;> simp [routes, valid, h, ih, and_assoc, Prod.ext_iff]

private theorem length_bound (q : Fin 4) (p : Trace) (hv : valid q p) :
    p.length ≤ (readBits p).length + (if q.val ≤ 1 then 1 else 0) := by
  induction p generalizing q with
  | nil => simp
  | cons e p ih =>
    obtain ⟨he, htail⟩ := hv
    have h := ih _ htail
    have changeBudget : ∀ (q : Fin 4) (e : Edge), e ∈ edges q →
        (if e.2.val ≤ 1 then 1 else 0) + 1 ≤
          (if e.1.isSome then 1 else 0) + (if q.val ≤ 1 then 1 else 0) := by decide
    have := changeBudget q e he
    rcases e with ⟨c,t⟩; cases c <;> simp [readBits, List.reduceOption_cons_of_some,
      List.reduceOption_cons_of_none] at * <;> omega

/-- **All accepting runs of the optional-gap automaton on a word.**
Return a finite set of complete edge traces from the initial state to the accepting state whose
consumed bits form exactly $w$. Distinct state choices are kept even when they read identical
labels, and the silent edge remains visible in the trace. Searching up to $|w|+1$ edges suffices
because after taking the only silent edge no run can reach its source again.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, pp. 35–37, lists and compares individual branches for two inputs.
Here the finite set is computed for any word; only complete accepting branches are enumerated. -/
def acceptingRuns (w : List Bool) : Finset Trace :=
  ((routes (w.length+1) 0).filter fun p => (p.map Prod.fst).reduceOption == w).toFinset

private theorem mem_runs (p : Trace) (w : List Bool) :
    p ∈ acceptingRuns w ↔ valid 0 p ∧ readBits p = w := by
  simp only [acceptingRuns, List.mem_toFinset, List.mem_filter, beq_iff_eq, mem_routes]
  change (_ ∧ _) ∧ readBits p = w ↔ _
  constructor
  · tauto
  · rintro ⟨hv, rfl⟩
    exact ⟨⟨hv, length_bound 0 p hv⟩, rfl⟩

private theorem toPath {p : Trace} {q : Fin 4} (h : valid q p) :
    machine.IsPath q 3 (p.map Prod.fst) := by
  induction p generalizing q with
  | nil => obtain rfl : q = 3 := h; exact .nil _
  | cons e p ih => exact .cons _ _ _ _ _ h.1 (ih h.2)

private theorem ofPath {q t : Fin 4} {cs : List (Option Bool)} (h : machine.IsPath q t cs) :
    t = 3 → ∃ p : Trace, valid q p ∧ p.map Prod.fst = cs := by
  induction h with
  | nil s => intro hs; exact ⟨[],hs,rfl⟩
  | cons t s u c cs hst _ ih =>
    intro hu
    obtain ⟨p,hv,rfl⟩ := ih hu
    exact ⟨(c,t)::p, ⟨hst,hv⟩, rfl⟩

/-- **The finite trace search agrees with epsilon-NFA acceptance.**
For every binary word $w$, the optional-gap machine accepts $w$ exactly when the enumerated set
of accepting edge traces is nonempty. Two different runs can end at the same state; counting
reachable states therefore need not count runs.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, pp. 35–37, derives acceptance from the existence of an accepting branch.
Here the explicit finite search is proved equivalent to native path semantics for every input. -/
theorem accepts_iff_runs (w : List Bool) : w ∈ machine.accepts ↔ (acceptingRuns w).Nonempty := by
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s,t,cs,hs,ht,hr,hp⟩
    obtain rfl : s = 0 := hs
    obtain rfl : t = 3 := ht
    obtain ⟨p,hv,he⟩ := ofPath hp rfl
    exact ⟨p, (mem_runs _ _).mpr ⟨hv, (congrArg List.reduceOption he).trans hr⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨hv,he⟩ := (mem_runs _ _).mp hp
    exact ⟨0,3,_,rfl,rfl,he,toPath hv⟩

private def residual (q : Fin 4) (w : List Bool) : Prop :=
  if q = 0 then [true,true] <:+: w ∨ [true,false,true] <:+: w else
  if q = 1 then [true] <+: w ∨ [false,true] <+: w else
  if q = 2 then [true] <+: w else True

private theorem sound {q : Fin 4} {p : Trace} (h : valid q p) : residual q (readBits p) := by
  induction p generalizing q with
  | nil => obtain rfl : q = 3 := h; simp [residual]
  | cons e p ih =>
    obtain ⟨he,ht⟩ := h
    have hr := ih ht
    have casesEdge : ∀ (q : Fin 4) (e : Edge), e ∈ edges q →
        (q = 0 ∧ e = (some false,0)) ∨ (q = 0 ∧ e = (some true,0)) ∨
        (q = 0 ∧ e = (some true,1)) ∨ (q = 1 ∧ e = (none,2)) ∨
        (q = 1 ∧ e = (some false,2)) ∨ (q = 2 ∧ e = (some true,3)) ∨
        (q = 3 ∧ e = (some false,3)) ∨ (q = 3 ∧ e = (some true,3)) := by decide
    rcases casesEdge q e he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [readBits, residual, List.infix_cons_iff, List.cons_prefix_cons,
      List.reduceOption_cons_of_some, List.reduceOption_cons_of_none] at hr ⊢
    all_goals tauto

private def loops (q : Fin 4) (w : List Bool) : Trace := w.map (fun b => (some b,q))

private theorem read_loops (q : Fin 4) (w : List Bool) : readBits (loops q w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simpa [loops, readBits, List.reduceOption_cons_of_some] using congrArg (List.cons b) ih

private theorem endLoops (w : List Bool) : valid 3 (loops 3 w) := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ⟨by cases b <;> decide, ih⟩

private theorem startLoops (w : List Bool) (p : Trace) (h : valid 0 p) :
    valid 0 (loops 0 w ++ p) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact ⟨by cases b <;> decide, ih⟩

private theorem realize (a b : List Bool) (c : Option Bool) (hc : c = none ∨ c = some false) :
    ∃ p : Trace, valid 0 p ∧ readBits p = a ++ true :: (c.toList ++ true :: b) := by
  let block : Trace := [(some true,1),(c,2),(some true,3)]
  refine ⟨loops 0 a ++ block ++ loops 3 b, ?_, ?_⟩
  · rw [List.append_assoc]
    apply startLoops
    refine ⟨by decide, ?_, ?_, endLoops b⟩
    · rcases hc with rfl | rfl <;> decide
    · change (some true,3) ∈ edges 2
      decide
  · have append (p q : Trace) : readBits (p ++ q) = readBits p ++ readBits q := by
      simp [readBits, List.reduceOption_append]
    rw [append, append, read_loops, read_loops, List.append_assoc]
    rcases hc with rfl | rfl <;> rfl

/-- **Two ones with at most one intervening zero characterize acceptance.**
A finite binary word is accepted by the four-state optional-gap machine exactly if it contains
$11$ or $101$ contiguously. The two ones are required, while the middle step may consume one
zero or no input at all. Other bits can occur before and after the chosen occurrence.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, diagram on p. 35 and accepted-language characterization on p. 37. Here
both directions refer to the native epsilon-NFA; the optional edge is not silently erased. -/
theorem accepts_iff_infix (w : List Bool) : w ∈ machine.accepts ↔
    [true,true] <:+: w ∨ [true,false,true] <:+: w := by
  rw [accepts_iff_runs]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hv,rfl⟩ := (mem_runs _ _).mp hp
    exact sound hv
  · rintro (⟨a,b,rfl⟩ | ⟨a,b,rfl⟩)
    · obtain ⟨p,hv,h⟩ := realize a b none (Or.inl rfl)
      exact ⟨p,(mem_runs _ _).mpr ⟨hv, by simpa using h⟩⟩
    · obtain ⟨p,hv,h⟩ := realize a b (some false) (Or.inr rfl)
      exact ⟨p,(mem_runs _ _).mpr ⟨hv, by simpa using h⟩⟩

/-- **Accepting-branch counts in the two worked input trees.**
On the six-bit input $010110$ there are exactly two completed accepting traces of the four-state
machine. On $010$ there are none. We count entire sequences of labels and destinations, not
endpoint states, unsuccessful attempts to take a transition, or all prefixes of a run.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.4.1, computation tree on p. 36 and the two acceptance counts on p. 37.
Here only the accepting counts are asserted, not a count of all rejected or stuck branches. -/
theorem worked_counts : (acceptingRuns [false,true,false,true,true,false]).card = 2 ∧
    (acceptingRuns [false,true,false]).card = 0 := by decide

end OptionalGap
