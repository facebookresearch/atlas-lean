/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Minimum unit head travel for ordered interval service -/

@[expose] public section
namespace TapeService

/-- **A request may be served at any integer address from its left through its right endpoint.**
Singleton intervals require one specific cell. No particular symbol content is assumed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies tape addresses and unit moves. Defined here. -/
structure Request where
  lo : Int
  hi : Int
  ordered : lo≤hi

/-- **The chosen service cell is the nearest point of the requested interval.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the head-motion model. Defined here. -/
def nearest (r : Request) (x : Int) := min r.hi (max r.lo x)

/-- **The sweep returns accumulated travel and its last service cell.**
The initial position is returned unchanged when there are no requests. The optional
journey from the last service to a prescribed finish is accounted for separately.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
unit head motion. Defined here. -/
def sweep : List Request → Int → Int × Int
  | [],x => (0,x)
  | r::s,x =>
    let y := nearest r x
    let z := sweep s y
    (|x-y|+z.1,z.2)

/-- **A route serves the requests in order and travels to its designated finish.**
The distance between service positions counts unit moves; no service charge or timing
constraint is imposed. Choosing a cell does not alter later service intervals.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape movement semantics. Defined here. -/
inductive Route : List Request → Int → Int → Int → Prop where
  | done (x f : Int) : Route [] x f |x-f|
  | serve {s : List Request} {x y f c : Int} (r : Request) :
      r.lo≤y → y≤r.hi → Route s y f c → Route (r::s) x f (|x-y|+c)

/-- **One sweep gives an attained minimum travel cost for every possible finishing address.**
After servicing the intervals, the optimum as a function of the finish is the accumulated
sweep cost plus distance from its last cell. A single list of greedy service choices
therefore works for all finishes, including a return to the initial address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the underlying head motion. Proved here. -/
theorem optimum (rs : List Request) (start finish : Int) :
    IsLeast {c | Route rs start finish c} ((sweep rs start).1+|(sweep rs start).2-finish|) := by
  have inside (r : Request) (x : Int) : r.lo≤nearest r x ∧ nearest r x≤r.hi := by
    have h := r.ordered; dsimp [nearest]; omega
  have gate (r : Request) (x y : Int) (lo : r.lo≤y) (hi : y≤r.hi) :
      |x-nearest r x|+|nearest r x-y|=|x-y| := by
    dsimp [nearest]; have h := r.ordered; rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]; omega
  have shift {s : List Request} {y f c : Int} (p : Route s y f c) (z : Int) :
      ∃ v,Route s z f v ∧ v≤|z-y|+c := by
    cases p with
    | done => refine ⟨_,.done ..,?_⟩; have tri := abs_add_le (z-y) (y-f)
              rwa [show z-y+(y-f)=z-f by ring] at tri
    | @serve s y a f cost r l h tail =>
      refine ⟨_,.serve r l h tail,?_⟩; have tri := abs_add_le (z-y) (y-a)
      rw [show z-y+(y-a)=z-a by ring] at tri; omega
  induction rs generalizing start with
  | nil =>
    refine ⟨by simpa [sweep] using Route.done start finish,?_⟩; intro c p; cases p; simp [sweep]
  | cons r s ih =>
    let p := nearest r start; let C := (sweep s p).1+|(sweep s p).2-finish|
    have best := ih p; obtain ⟨lo,hi⟩ := inside r start
    change IsLeast _ ((|start-p|+(sweep s p).1)+|(sweep s p).2-finish|)
    rw [add_assoc]; refine ⟨Route.serve r lo hi best.1,?_⟩; intro z h; cases h with
    | @serve _ _ a _ v _ la ha tail =>
      obtain ⟨cost,leg,cap⟩ := shift tail p; have low := best.2 leg; have eq := gate r start a la ha
      dsimp [p] at *; omega

end TapeService
