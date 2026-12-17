/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.PDA.Basic
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# The middle-letter pushdown computation

Read once, guessing on a one when to stop pushing. The table can inspect the endmarker and
stay put; it can also pop the bottom while input remains, which halts but is not acceptance.
We distinguish these outcomes instead of replacing every unsuccessful run by rejection.
-/

@[expose] public section

namespace Cslib.Automata.MiddleLetter
open Relation
private abbrev W := List Bool
private abbrev Raw := PDA.Config Bool Bool Bool
private abbrev Act := Bool × Bool × List Bool

/-- **Transition table for guessing the central one.**
The state bit is false before the guess and true afterwards. The lookahead is a binary letter
or the final blank, and the top symbol is false for bottom and true for a counter mark. A
returned triple gives new state, whether to advance the head, and the replacement for the
popped symbol (top first). Only a one before the guess offers two instructions.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.6.3,
pp. 118–119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source uses $b$ as the middle symbol and writes the top at the opposite end of the stack. -/
def table : Bool → Option Bool → Bool → List (Bool × Bool × List Bool)
  | false,none,t => [(false,false,[t])]
  | false,some false,t => [(false,true,[true,t])]
  | false,some true,t => [(false,true,[true,t]),(true,true,[t])]
  | true,_,false => [(true,false,[])]
  | true,some _,true => [(true,true,[])]
  | true,none,true => [(true,false,[true])]

/-- **One physical step on an unread suffix and a real stack.**
A configuration contains the phase bit, unread word and stack. Empty stack means halt, with no
successor; it accepts only when the unread word is empty too. Otherwise apply exactly one table
entry to the lookahead and top, allowing a stationary head. Divergent self-loops remain present.

Source: Maheshwari–Smid, 29 August 2024, §3.6.3, p. 119 and §3.5, pp. 114–115,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses the source's
lookahead/stay convention rather than a free epsilon move at arbitrary input positions. -/
def successors (c : PDA.Config Bool Bool Bool) : List (PDA.Config Bool Bool Bool) :=
  match c.stack with
  | [] => []
  | t::s => (table c.state c.input.head? t).map fun (q,advance,push) =>
      ⟨q,if advance then c.input.tail else c.input,push++s⟩
private def pile (n : ℕ) := List.replicate n true ++ [false]
private def pre (w : W) (k : ℕ) : Raw := ⟨false,w,pile k⟩
private def post (w : W) (k : ℕ) : Raw := ⟨true,w,pile k⟩
private def halt (w : W) : Raw := ⟨true,w,[]⟩
private inductive Compressed where | before (w : W) (k : ℕ) | after (w : W) (k : ℕ) | ended (w : W)
private def real : Compressed → Raw
  | .before w k => pre w k | .after w k => post w k | .ended w => halt w
private def next : Compressed → List Compressed
  | .ended _ => []
  | .before [] k => [.before [] k]
  | .before (false::w) k => [.before w (k+1)]
  | .before (true::w) k => [.before w (k+1),.after w k]
  | .after w 0 => [.ended w]
  | .after [] (k+1) => [.after [] (k+1)]
  | .after (_::w) (k+1) => [.after w k]
private theorem decode_step (s : Compressed) : successors (real s) = (next s).map real := by
  cases s with
  | ended w => rfl
  | before w k => cases w with
    | nil => cases k <;> rfl
    | cons b w => cases b <;> cases k <;> rfl
  | after w k => cases k <;> cases w <;> rfl
private abbrev Step (s t : Raw) := t ∈ successors s
private abbrev Path (s t : Raw) (d : ℕ) := RelatesInSteps Step s t d
private theorem physical {a b} (h : b ∈ next a) : Step (real a) (real b) := by
  unfold Step; rw [decode_step]; exact List.mem_map_of_mem h

-- Capture the invariant backwards, including the clock. A before-state can accept exactly by
-- selecting a future one with the right number of letters remaining; an after-state has no
-- further choices.
private def needed : Compressed → ℕ → Prop
  | .before w k,d => ∃ l r : W, w = l ++ true::r ∧ r.length = k+l.length ∧ d = w.length+1
  | .after w k,d => w.length = k ∧ d = w.length+1
  | .ended w,d => w = [] ∧ d = 0
private theorem prepend (b : Bool) (w : W) (k d) (h : needed (.before w (k + 1)) d) :
    needed (.before (b::w) k) (d+1) := by
  obtain ⟨l,r,eq,hl,rfl⟩ := h
  exact ⟨b::l,r,by simp [eq],by simp; omega,rfl⟩
private theorem back {a b d} (h : b ∈ next a) (win : needed b d) : needed a (d+1) := by
  cases a with
  | ended => simp [next] at h
  | before w k => cases w with
    | nil => obtain rfl := List.mem_singleton.mp h; simp [needed] at win
    | cons v w => cases v with
      | false => obtain rfl := List.mem_singleton.mp h; exact prepend _ _ _ _ win
      | true =>
        simp only [next,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl
        · exact prepend _ _ _ _ win
        · exact ⟨[],w,rfl,by simpa using win.1,by simp [win.2]⟩
  | after w k => cases k with
    | zero => obtain rfl := List.mem_singleton.mp h; obtain ⟨rfl,rfl⟩ := win; exact ⟨rfl,rfl⟩
    | succ k => cases w with
      | nil => obtain rfl := List.mem_singleton.mp h; simp [needed] at win
      | cons v w => obtain rfl := List.mem_singleton.mp h; exact ⟨by simp [win.1],by simp [win.2]⟩
private theorem all_paths {q : Bool} {c : Raw} {d : ℕ} (p : Path c ⟨q, [], []⟩ d) :
    ∀ s, real s = c → needed s d := by
  induction p using RelatesInSteps.head_induction_on with
  | hrefl =>
    intro s eq; cases s with
    | before w k => cases k <;> simp [real,pre,pile,List.replicate_succ] at eq
    | after w k => cases k <;> simp [real,post,pile,List.replicate_succ] at eq
    | ended w => have hw := congrArg PDA.Config.input eq; exact ⟨hw,rfl⟩
  | hhead step _ ih =>
    intro s eq; rw [←eq] at step; change _ ∈ successors (real s) at step
    rw [decode_step] at step; obtain ⟨b,hb,eq⟩ := List.mem_map.mp step
    exact back hb (ih _ eq)
private theorem scan (l r : W) (k : ℕ) : Path (pre (l++r) k) (pre r (k+l.length)) l.length := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    have first : Step (pre (b::(l++r)) k) (pre (l++r) (k+1)) :=
      physical (a := .before (b::(l++r)) k) (b := .before (l++r) (k+1)) (by cases b <;> simp [next])
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      RelatesInSteps.head _ _ _ _ first (ih (k+1))
private theorem drain (r : W) (k : ℕ) : Path (post r k) (post (r.drop k) (k-r.length))
    (min k r.length) := by
  induction r generalizing k with
  | nil => simp
  | cons b r ih => cases k with
    | zero => simp
    | succ k =>
      have one := physical (a := .after (b::r) (k+1)) (b := .after r k) (by simp [next])
      simpa [real,Nat.succ_min_succ] using RelatesInSteps.head _ _ _ _ one (ih k)
private theorem pivotPath (l r : W) :
    Path (pre (l ++ true::r) 0) (post r l.length) (l.length+1) := by
  have p := scan l (true::r) 0; simp only [Nat.zero_add] at p
  exact .tail _ _ _ _ p (physical (a := .before (true::r) l.length) (b := .after r l.length)
    (by simp [next]))
private theorem popEnd (w : W) : Step (post w 0) (halt w) :=
  physical (a := .after w 0) (b := .ended w) (by simp [next])

/-- **The accepting runs have one possible pivot and one exact clock.**
For any binary input $w$, an empty-stack, empty-input computation in exactly $d$ table steps
exists if and only if $w$ splits around a one into two equally long words and $d=|w|+1$.
The pivot consumes one input letter; popping the bottom costs the last, stationary step. Even
length and a central zero both rule out acceptance, including when other positions contain ones.

Source: Maheshwari–Smid, 29 August 2024, §3.6.3, pp. 118–119,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source specifies
the transitions and their accepted language; the exact step count is proved for that table. -/
theorem accepts_iff (w : List Bool) (d : ℕ) :
    (∃ q : Bool, RelatesInSteps (fun s t => t ∈ successors s) ⟨false,w,[false]⟩ ⟨q, [], []⟩ d) ↔
      ∃ l r : List Bool, w = l ++ true :: r ∧ l.length = r.length ∧ d = w.length+1 := by
  constructor
  · rintro ⟨q,h⟩; obtain ⟨l,r,eq,sz,t⟩ := all_paths h (.before w 0) rfl
    exact ⟨l,r,eq,by omega,t⟩
  · rintro ⟨l,r,rfl,sz,rfl⟩; refine ⟨true,?_⟩
    have pop := drain r l.length
    rw [sz,List.drop_length,Nat.sub_self,min_self] at pop
    have pref := pivotPath l r; rw [sz] at pref
    have path := pref.trans (RelatesInSteps.tail _ _ _ _ pop (popEnd []))
    change Path (pre (l ++ true::r) 0) (halt []) ((l ++ true::r).length+1)
    simpa only [List.length_append,List.length_cons,sz,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using path

/-- **Outcomes of all possible pivot positions.**
Select a particular one, with prefix $l$ and suffix $r$. After pushing the prefix and consuming
the pivot, the machine pops $\min(|l|,|r|)$ marks. If the suffix is at least as long as the
prefix, the next step empties the stack, leaving precisely the suffix after its first $|l|$
letters. Otherwise the machine reaches a stationary post-guess self-loop at the endmarker.
Rejecting early halts and infinite branches are therefore not conflated.

Source: Maheshwari–Smid, 29 August 2024, §3.6.3, transition cases, p. 119,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Residual input, stack
height and branch clocks are consequences of the specific transition table. -/
theorem pivot_outcomes (l r : List Bool) :
    let reached : PDA.Config Bool Bool Bool := ⟨true,r.drop l.length,
      List.replicate (l.length-r.length) true ++ [false]⟩
    RelatesInSteps (fun s t => t ∈ successors s) ⟨false,l++true::r,[false]⟩ reached
      (l.length+1+min l.length r.length) ∧
    (if l.length ≤ r.length then successors reached = [⟨true,r.drop l.length,[]⟩]
     else successors reached = [reached]) := by
  refine ⟨(pivotPath l r).trans (drain r l.length),?_⟩
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h]; exact decode_step (.after (r.drop l.length) 0)
  · have empty : r.drop l.length = [] := List.drop_eq_nil_of_le (by omega)
    rw [empty]; obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l.length-r.length ≠ 0)
    rw [hk]; exact decode_step (.after [] (k+1))

/-- **Skipping every possible guess produces a genuine infinite branch.**
For any input, reach the pre-guess state on blank in exactly the input length in steps, with one
stack mark per consumed letter. Its successor list contains only the same configuration. Hence
on even an accepted input the nondeterministic machine need not halt along every branch.

Source: Maheshwari–Smid, 29 August 2024, §3.6.3, p. 119,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The stationary blank
rules are retained rather than replaced by a halting reject state. -/
theorem skip_all (w : List Bool) :
    let last : PDA.Config Bool Bool Bool := ⟨false,[],List.replicate w.length true ++ [false]⟩
    RelatesInSteps (fun s t => t ∈ successors s) ⟨false,w,[false]⟩ last w.length ∧
      successors last = [last] := by
  refine ⟨?_,decode_step (.before [] w.length)⟩
  change Path (pre w 0) (pre [] w.length) w.length
  simpa using scan w [] 0

private def tally : ℕ → Raw → ℕ
  | 0,c => if c.input.isEmpty && c.stack.isEmpty then 1 else 0
  | d+1,c => ((successors c).map (tally d)).sum
private theorem positive (c : Raw) (d : ℕ) :
    0 < tally d c ↔ ∃ q : Bool, Path c ⟨q, [], []⟩ d := by
  induction d generalizing c with
  | zero =>
    rcases c with ⟨q,w,s⟩; simp only [tally,Path,RelatesInSteps.zero_iff]
    cases w <;> cases s <;> simp
  | succ d ih =>
    simp only [tally,List.sum_pos_iff_exists_pos_nat,List.mem_map]; constructor
    · rintro ⟨v,⟨t,ht,rfl⟩,pos⟩; obtain ⟨q,path⟩ := (ih t).mp pos
      exact ⟨q,RelatesInSteps.head _ _ _ _ ht path⟩
    · rintro ⟨q,path⟩; obtain ⟨t,step,h⟩ := path.succ'
      exact ⟨_,⟨t,step,rfl⟩,(ih t).mpr ⟨q,h⟩⟩
private theorem atMostOne (a : Compressed) (d : ℕ) : tally d (real a) ≤ 1 := by
  induction d generalizing a with
  | zero => simp only [tally]; split <;> decide
  | succ d ih =>
    rw [tally,decode_step,List.map_map]
    cases a with
    | ended w => exact Nat.zero_le _
    | after w k => cases k with
      | zero => simpa [next] using ih (.ended w)
      | succ k => cases w with
        | nil => simpa [next] using ih (.after [] (k+1))
        | cons b w => simpa [next] using ih (.after w k)
    | before w k => cases w with
      | nil => simpa [next] using ih (.before [] k)
      | cons b w => cases b with
        | false => simpa [next] using ih (.before w (k+1))
        | true =>
          let a := Compressed.before w (k+1); let z := Compressed.after w k
          change tally d (real a) + (tally d (real z) + 0) ≤ 1
          have ub := ih a; have uz := ih z
          by_cases ha : 0 < tally d (real a)
          · by_cases hz : 0 < tally d (real z)
            · obtain ⟨_,pa⟩ := (positive _ _).mp ha; obtain ⟨_,pz⟩ := (positive _ _).mp hz
              obtain ⟨l,r,eq,len,_⟩ := all_paths pa a rfl
              have full : w.length = k := (all_paths pz z rfl).1
              have total := congrArg List.length eq
              simp only [List.length_append,List.length_cons] at total
              omega
            · omega
          · omega

/-- **Count the accepting instruction histories of a given length.**
From the initial scan state, sum the numbers of accepting continuations over the actual
successor lists. At clock zero count one only for a halted configuration with no unread input.
The count is of paths, not just distinct endpoints. A stationary transition costs one step.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§3.6.3, pp. 118–119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text gives the nondeterministic table; the count of accepting histories is defined here. -/
@[no_expose] def acceptingRuns (w : List Bool) (d : ℕ) : ℕ := tally d (pre w 0)

/-- **Unambiguity of the two-state middle-letter machine.**
For every input and every clock there is at most one accepting instruction history. Exactly
one occurs if and only if the center is a one between equal-length halves and the clock is one
more than the input length. This is not deterministic execution: other branches can reject or
loop forever on the very same word.

Source: proved here from the explicit transition table in Maheshwari–Smid, 29 August 2024,
§3.6.3, p. 119, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source asserts recognition and describes the guess; it does not state the path-count formula. -/
theorem unambiguous (w : List Bool) (d : ℕ) : acceptingRuns w d ≤ 1 ∧
    (acceptingRuns w d = 1 ↔ ∃ l r : List Bool, w = l ++ true :: r ∧
      l.length = r.length ∧ d = w.length + 1) := by
  have ub := atMostOne (.before w 0) d
  change acceptingRuns w d ≤ 1 at ub
  have iff := (positive (pre w 0) d).trans (accepts_iff w d)
  exact ⟨ub,(show acceptingRuns w d = 1 ↔ 0 < acceptingRuns w d by omega).trans iff⟩

end Cslib.Automata.MiddleLetter
