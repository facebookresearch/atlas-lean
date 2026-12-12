/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.PCP
import Mathlib.Tactic

/-! # Prefix residuals for Post correspondence witnesses -/

@[expose] public section
namespace DominoResidual
open Cslib.Decidability.Post

/-- **Remove equal leading letters and remember an unmatched suffix.**
If unequal letters meet, return failure. Otherwise at least one component of the returned
pair is empty. A mismatch at the front can never be repaired by appending more tiles.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a local
verifier for the positive correspondence examples, not a decision procedure for instances
without a length bound. -/
def cancel {A : Type*} [DecidableEq A] : List A → List A → Option (Domino A)
  | [],r => some ([],r)
  | a::s,[] => some (a::s,[])
  | a::s,b::t => if a=b then cancel s t else none

/-- **Consume a sequence of tiles starting from a previous residual.**
Append each tile to the unmatched sides only. Failure propagates unchanged; a successful
full equality is represented by two empty lists, not by failure.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the
streaming correspondence check used here. -/
def feed {A : Type*} [DecidableEq A] : Option (Domino A) → List (Domino A) → Option (Domino A)
  | v,[] => v
  | v,d::ds => feed (v.bind fun (a,b) => cancel (a++d.1) (b++d.2)) ds

private def fits {A : Type*} : Option (Domino A) → List A → List A → Prop
  | none,_,_ => False
  | some (a,b),x,y => a++x=b++y
private theorem norm {A : Type*} [DecidableEq A] (a b x y : List A) :
    fits (cancel a b) x y ↔ a++x=b++y := by
  induction a generalizing b with
  | nil => rfl
  | cons v a ih => cases b with
    | nil => rfl
    | cons w b =>
      by_cases h : v=w
      · simpa [cancel,h] using ih b
      · simp [cancel,h,fits]

/-- **Residual verification preserves equality under every possible continuation.**
Starting from empty residuals and consuming any tile sequence, the remaining sides become
equal after appending two continuation words precisely when the original full sides do.
The verdict therefore agrees with the concatenation test, independent of tile lengths,
including empty sides. A Post solution additionally requires a nonempty allowed tile list.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This strengthens
final equality to a continuation invariant for the verifier. -/
theorem continuation {A : Type*} [DecidableEq A] (ds : List (Domino A)) (x y : List A) :
    (∃ a b, feed (some ([],[])) ds=some (a,b) ∧ a++x=b++y) ↔ top ds++x=bottom ds++y := by
  have fold (v : Option (Domino A)) : fits (feed v ds) x y ↔ fits v (top ds++x) (bottom ds++y) := by
    induction ds generalizing v with
    | nil => cases v <;> simp [feed,top,bottom,fits]
    | cons d ds ih => cases v with
      | none => simpa [feed,fits] using ih none
      | some p =>
        obtain ⟨a,b⟩ := p
        have h := (ih (cancel (a++d.1) (b++d.2))).trans (norm ..)
        simpa [feed,top,bottom,fits,List.append_assoc] using h
  have h := fold (some ([],[])); cases e : feed (some ([],[])) ds with
  | none => simpa [e,fits] using h
  | some v => obtain ⟨a,b⟩ := v; simpa [e,fits] using h

private def table : List (Domino Bool) :=
  [([false],[true,false,false]),([false,true],[false,false]),
    ([true,true,false],[true,true])]
private def seqs {A : Type*} (p : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => p.flatMap fun d => (seqs p k).map (d::·)

/-- **The displayed three-tile instance has a unique shortest solution.**
Indexing the displayed pairs in order by $a,b,c$, only $cbca$ passes with positive length
at most four. All four length layers are enumerated below. Concatenating its actual tile
sides gives $110011100$. This is a bounded minimality assertion for this instance only.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tile pairs and the sequence. Their bit content and the uniqueness through length
four are checked here. -/
theorem shortest : ∃ p : List (Domino Bool), p = [([false],[true,false,false]),
    ([false,true],[false,false]),([true,true,false],[true,true])] ∧
    ∀ ds, ds.length ≤ 4 → (IsSolution p ds ↔ ds = [p[2]!,p[1]!,p[2]!,p[0]!]) := by
  refine ⟨table,rfl,?_⟩
  have mem (k : Nat) (ds : List (Domino Bool)) (len : ds.length=k) (ok : ∀ d ∈ ds, d ∈ table) :
      ds ∈ seqs table k := by
    induction ds generalizing k with
    | nil => subst k; simp [seqs]
    | cons d ds ih => subst k; exact List.mem_flatMap.mpr ⟨d,ok d (by simp),List.mem_map.mpr
        ⟨ds,ih _ rfl (fun c hc => ok c (by simp [hc])),rfl⟩⟩
  let all := (List.range 4).flatMap (fun i => seqs table (i+1))
  have test : all.filter (fun z => decide (top z=bottom z)) =
      [[table[2]!,table[1]!,table[2]!,table[0]!]] := by decide +revert
  intro ds le; constructor
  · rintro ⟨non,ok,eq⟩; have hlen : 0 < ds.length := List.length_pos_iff.mpr non
    have m : ds ∈ all := List.mem_flatMap.mpr ⟨ds.length-1,List.mem_range.mpr (by omega),
      mem _ ds (by omega) ok⟩
    have e : ds ∈ all.filter (fun z => decide (top z=bottom z)) :=
      List.mem_filter.mpr ⟨m,decide_eq_true eq⟩
    simpa [test] using e
  · rintro rfl; simp [IsSolution,table,top,bottom]

end DominoResidual
