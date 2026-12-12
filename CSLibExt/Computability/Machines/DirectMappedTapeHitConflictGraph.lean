/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Bank conflicts forced by selected tape reads -/

@[expose] public section
namespace BankConflict
open Finset

/-- **A bank holds the most recently requested key mapped to its address.**
Read the history most recent first. An untouched bank has no resident key.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and reads, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
addressed tape cells. This one-entry bank model is local. Defined here. -/
def resident {I B : Type*} [DecidableEq B] (bank : I → B) (b : B) : List I → Option I
  | [] => none | x::s => if bank x=b then some x else resident bank b s

/-- **Marked accesses require a hit; every access updates the history, even if unmarked.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and reads, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed reads. The required-hit transcript is local. Defined here. -/
def Works {I B : Type*} [DecidableEq B] (bank : I → B) (past : List I) : List (I × Bool) → Prop
  | [] => True | (x,m)::s => (m=true → resident bank (bank x) past=some x) ∧ Works bank (x::past) s

/-- **A marked repeat adds conflicts with the letters since its last visit.**
The first coordinate rejects a cold marked access. The second gathers all required
inequalities as pairs of tape blocks. No bank allocation is used by the compiler.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and reads, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addresses. The conflict compilation is local. Defined here. -/
def compile {I : Type*} [DecidableEq I] (past : List I) : List (I × Bool) → Bool × Finset (I × I)
  | [] => (true,∅)
  | (x,m)::s => let (ok,E) := compile (x::past) s
                 let K := (past.takeWhile (· != x)).toFinset.image (fun y => (x,y))
                 ((!m || decide (x ∈ past)) && ok,(if m then K else ∅) ∪ E)

/-- **A graph edge is encoded by two unmarked reads and a marked return to the first block.**
The construction uses only the named block pairs, independently of the banks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and reads, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The uniform stream encoding is local. Defined here. -/
def stream {I : Type*} : List (I × I) → List (I × Bool)
  | [] => [] | (a,b)::s => (a,false)::(b,false)::(a,true)::stream s

/-- **Direct-mapped hit feasibility is exactly graph coloring, and arbitrary graphs occur.**
A required hit must have an earlier occurrence; every intervening distinct block
must use another bank. Conversely the graph of any finite list of loop-free conflicts
is represented by concatenating three-access tests. Earlier bank contents need no
reset between tests. This gives equivalence for each particular allocation, not just
an equality of minimum bank counts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and reads, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape addresses. The characterization and converse construction are local. Proved here. -/
theorem characterize {I B : Type*} [DecidableEq I] [DecidableEq B] (bank : I → B) :
    (∀ past s,Works bank past s ↔ (compile past s).1=true ∧
      ∀ p ∈ (compile past s).2,bank p.1≠bank p.2) ∧
      ∀ edges : List (I × I),(∀ p ∈ edges,p.1≠p.2) →
        (stream edges).length=3*edges.length ∧
          ∀ past,Works bank past (stream edges) ↔ ∀ p ∈ edges,bank p.1≠bank p.2 := by
  have hit (x) (past : List I) : resident bank (bank x) past=some x ↔
      x ∈ past ∧ ∀ y ∈ past.takeWhile (· != x),bank x≠bank y := by
    induction past with
    | nil => simp [resident]
    | cons y s ih => by_cases eq : y=x
                     · subst y; simp [resident]
                     · by_cases same : bank y=bank x
                       · simp [resident,same,eq,show (y != x)=true by simpa using eq]
                       · simp [resident,same,eq,Ne.symm eq,Ne.symm same,ih]
  constructor
  · intro past s; induction s generalizing past with
    | nil => simp [Works,compile]
    | cons r s ih => obtain ⟨x,m⟩ := r; cases m <;> simp [Works,compile,ih,hit]; grind
  · intro edges ok; induction edges with
    | nil => exact ⟨rfl,by simp [stream,Works]⟩
    | cons p edges ih =>
      obtain ⟨a,b⟩ := p; have diff := ok (a,b) (by simp)
      obtain ⟨len,valid⟩ := ih (by intro p m; exact ok _ (List.mem_cons_of_mem _ m))
      refine ⟨by simp [stream,len]; omega,?_⟩
      intro past; cases eq : decide (bank b=bank a) <;> simp_all [stream,Works,resident,ne_comm]

end BankConflict
