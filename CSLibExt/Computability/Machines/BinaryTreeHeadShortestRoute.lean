/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A geodesic between two binary-tree tape cells -/

@[expose] public section
namespace TreeTravel

/-- **Apply parent or child moves on reverse-stack addresses.**
The nearest edge to the head is first. None moves to the parent, clamped at the root;
a present bit selects a child. Reversing a usual root-first address gives this stack.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the
tape-head directions of the tree-machine exercise. -/
def follow (s : List Bool) : List (Option Bool) → List Bool
  | [] => s | m::w => follow (match m with | none => s.tail | some b => b::s) w

/-- **Remove the longest shared prefix and retain the two unmatched address tails.**
This function uses ordinary root-first order. Reaching their last common ancestor from
the first cell requires popping the old unmatched tail; descending uses the new one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
supplies the tree tape. Prefix cancellation here constructs a route. -/
def trim : List Bool → List Bool → List Bool × List Bool
  | a::u,b::v => if a=b then trim u v else (a::u,b::v)
  | u,v => (u,v)

/-- **Climb to the common ancestor and then visit the target by child moves.**
The construction knows both addresses; it need not search the tree for a marked cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This realizes the
address-level route for the tree-head movement model. -/
def route (u v : List Bool) :=
  let (a,b) := trim u v
  List.replicate a.length (none : Option Bool) ++ b.map some

/-- **Cancelling the common prefix gives an attaining shortest motion word.**
For any source and destination the route uses exactly the sum of the two unmatched
lengths. No alternative sequence can do better, even with clamped root moves allowed.
This cost counts head motions on the tree itself and is unrelated to the time required
to store addresses on a standard linear tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 11, pp. 19–20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source asks for
a simulation. This instead proves the exact metric in the original tree-head model for two
given addresses. -/
theorem shortest (u v : List Bool) :
    follow u.reverse (route u v)=v.reverse ∧
    (route u v).length=(trim u v).1.length+(trim u v).2.length ∧
    ∀ w, follow u.reverse w=v.reverse → (route u v).length≤w.length := by
  let dist (x y : List Bool) := (trim x y).1.length+(trim x y).2.length
  have ctor (a : Bool) (x y : List Bool) : trim (a::x) (a::y)=trim x y := by simp [trim]
  have appDist (x y : List Bool) (b : Bool) : dist (x++[b]) y≤dist x y+1 ∧
      dist x y≤dist (x++[b]) y+1 := by
    induction x generalizing y with
    | nil => cases y with
      | nil => simp [dist,trim]
      | cons c y => by_cases e : b=c <;> simp [dist,trim,e] <;> omega
    | cons a x ih => cases y with
      | nil => simp [dist,trim]
      | cons c y => by_cases e : a=c
                    · subst c; simpa only [List.cons_append,dist,ctor] using ih y
                    · simp [dist,trim,e]; omega
  have diag (x : List Bool) : dist x x=0 := by induction x <;> simp_all [dist,trim]
  have lower (w : List (Option Bool)) (x : List Bool) (h : follow x w=v.reverse) :
      dist x.reverse v≤w.length := by
    induction w generalizing x with
    | nil => change x=v.reverse at h; simp [h,diag]
    | cons m w ih => cases m with
      | some b => have tail := ih (b::x) h; have := appDist x.reverse v b
                  simp only [List.reverse_cons] at tail
                  simpa only [List.length_cons] using (by omega : _≤w.length+1)
      | none => cases x with
        | nil => have tail := ih [] h; simp only [List.length_cons]; omega
        | cons b x => have tail := ih x h; have := appDist x.reverse v b
                      simp only [List.reverse_cons,List.length_cons]; omega
  have unwind (a b s : List Bool) : follow (a.reverse++s)
      (List.replicate a.length none++b.map some)=b.reverse++s := by
    have down (x t : List Bool) : follow t (x.map some)=x.reverse++t := by
      induction x generalizing t with
      | nil => simp [follow]
      | cons a x ih => simp [follow,ih,List.reverse_cons,List.append_assoc]
    induction a using List.reverseRecOn with
    | nil => simp [down]
    | append_singleton a c ih => simp [List.replicate_succ,follow,ih,List.reverse_append]
  have reach (x y carry : List Bool) : follow (x.reverse++carry) (route x y)=y.reverse++carry := by
    induction x generalizing y carry with
    | nil => simpa [route,trim] using unwind [] y carry
    | cons a x ih => cases y with
      | nil => simpa [route,trim] using unwind (a::x) [] carry
      | cons b y => by_cases e : a=b
                    · subst b
                      simpa [route,ctor,List.reverse_cons,List.append_assoc] using ih y (a::carry)
                    · simpa [route,trim,e] using unwind (a::x) (b::y) carry
  have size (x y : List Bool) : (route x y).length=dist x y := by simp [route,dist]
  refine ⟨by simpa using reach u v [],size ..,?_⟩; intro w h
  rw [size]; simpa using lower w u.reverse h

end TreeTravel
