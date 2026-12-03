/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.PFun

/-!
# Round-trip laws for partial lenses

A lens reads a view from a source and puts an edited view back into the source. Both operations
may be undefined. The order on `Part` is the extension order: a bound on the result of a
round trip constrains it only when that round trip is defined.

## References

* J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, *Combinators for
  bidirectional tree transformations: a linguistic approach to the view-update problem*, §3.
-/

@[expose] public section

namespace Bidirectional

/-- A partial lens from source type `S` to view type `V`. Its putback takes the new view first
and the original source second. No law or totality condition is imposed on the operations. -/
structure PartialLens (S V : Type*) where
  /-- Read the view of a source. -/
  get : S →. V
  /-- Put an edited view back into a source. -/
  put : V → S → Part S

namespace PartialLens

variable {S V : Type*} (l : PartialLens S V)

/-- On the specified source and view sets, defined results stay in the appropriate set. A
successful GetPut returns the original source; a successful PutGet returns the requested view. -/
structure WellBehavedOn (C : Set S) (A : Set V) : Prop where
  get_mem : ∀ s ∈ C, ∀ v ∈ l.get s, v ∈ A
  put_mem : ∀ v ∈ A, ∀ s ∈ C, ∀ s' ∈ l.put v s, s' ∈ C
  getPut : ∀ s ∈ C, (l.get s).bind (fun v ↦ l.put v s) ≤ Part.some s
  putGet : ∀ v ∈ A, ∀ s ∈ C, (l.put v s).bind l.get ≤ Part.some v

/-- For a source in `C` and two views in `A`, a very well-behaved lens satisfies PutPut: if
both successive putbacks succeed, putting just the last view into the original source succeeds
with the same result. The reverse implication is not required. -/
structure VeryWellBehavedOn (C : Set S) (A : Set V) : Prop extends l.WellBehavedOn C A where
  putPut : ∀ v ∈ A, ∀ v' ∈ A, ∀ s ∈ C, (l.put v s).bind (l.put v') ≤ l.put v' s

/-- Every read and every putback on the specified sets is defined. This is a domain condition;
by itself it does not imply the round-trip laws. -/
def DefinedOn (C : Set S) (A : Set V) : Prop :=
  (∀ s ∈ C, (l.get s).Dom) ∧ ∀ v ∈ A, ∀ s ∈ C, (l.put v s).Dom

/-- A total lens from `C` to `A` is well behaved and is defined on all the required inputs
(Foster et al., Definition 3.3). It need not satisfy PutPut. -/
def TotalOn (C : Set S) (A : Set V) : Prop :=
  l.WellBehavedOn C A ∧ l.DefinedOn C A

/-- Regard a pair of total operations as a partial lens. -/
def ofTotal (get : S → V) (put : V → S → S) : PartialLens S V :=
  ⟨fun s ↦ Part.some (get s), fun v s ↦ Part.some (put v s)⟩

private theorem some_le_some_iff {T : Type*} {a b : T} : Part.some a ≤ Part.some b ↔ a = b :=
  ⟨fun h ↦ Part.mem_some_iff.mp (h a (Part.mem_some a)), fun h ↦ h ▸ le_rfl⟩

/-- For total operations on the whole types, well-behavedness is exactly the two ordinary
round-trip equations. -/
theorem ofTotal_wellBehavedOn_iff (get : S → V) (put : V → S → S) :
    (ofTotal get put).WellBehavedOn Set.univ Set.univ ↔
      (∀ s, put (get s) s = s) ∧ ∀ v s, get (put v s) = v := by
  constructor
  · intro h
    constructor
    · intro s
      simpa only [ofTotal, Part.bind_some, some_le_some_iff] using
        h.getPut s (Set.mem_univ s)
    · intro v s
      simpa only [ofTotal, Part.bind_some, some_le_some_iff] using
        h.putGet v (Set.mem_univ v) s (Set.mem_univ s)
  · rintro ⟨h₁, h₂⟩
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro s _
      simpa only [ofTotal, Part.bind_some, some_le_some_iff] using h₁ s
    · intro v _ s _
      simpa only [ofTotal, Part.bind_some, some_le_some_iff] using h₂ v s

/-- For total operations on the whole source and view types, very well-behavedness adds precisely
 the last-write-wins equation. -/
theorem ofTotal_veryWellBehavedOn_iff (get : S → V) (put : V → S → S) :
    (ofTotal get put).VeryWellBehavedOn Set.univ Set.univ ↔
      (ofTotal get put).WellBehavedOn Set.univ Set.univ ∧
        ∀ v v' s, put v' (put v s) = put v' s := by
  constructor
  · intro h
    refine ⟨h.toWellBehavedOn, ?_⟩
    intro v v' s
    simpa only [ofTotal, Part.bind_some, some_le_some_iff] using
      h.putPut v (Set.mem_univ v) v' (Set.mem_univ v') s (Set.mem_univ s)
  · rintro ⟨h, hpp⟩
    refine ⟨h, ?_⟩
    intro v _ v' _ s _
    simpa only [ofTotal, Part.bind_some, some_le_some_iff] using hpp v v' s

end PartialLens
end Bidirectional
