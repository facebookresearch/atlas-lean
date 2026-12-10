/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

variable {k : ℕ}

/-- **Cylinder intersections.** A set of input tuples is a cylinder intersection if it can be
specified by one constraint for each party, using only the coordinates other than that party's.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Definition 4.3 and the two-party observation, p. 56;
Fact 4.4, p. 57. -/
def IsCylinderIntersection (X : Fin k → Type*) (S : Set ((i : Fin k) → X i)) : Prop :=
  ∃ C : (i : Fin k) → Set ((j : {j // j ≠ i}) → X j.val),
    ∀ x, x ∈ S ↔ ∀ i, (fun j : {j : Fin k // j ≠ i} => x j.val) ∈ C i

/-- **Closure of cylinder intersections.** Intersecting any two cylinder intersections on the
same product of input spaces gives another cylinder intersection.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Definition 4.3 and the two-party observation, p. 56;
Fact 4.4, p. 57. -/
theorem cylinder_intersection_closed {X : Fin k → Type*} {S T : Set ((i : Fin k) → X i)}
    (hS : IsCylinderIntersection X S) (hT : IsCylinderIntersection X T) :
    IsCylinderIntersection X (S ∩ T) := by
  obtain ⟨C, hc⟩ := hS
  obtain ⟨D, hd⟩ := hT
  refine ⟨fun i => C i ∩ D i, fun x => ?_⟩
  simp only [Set.mem_inter_iff, hc, hd, forall_and]

/-- **Two-party cylinders give exactly rectangles.** In a product $X\times Y$, an intersection
of a set independent of the first input and a set independent of the second input is exactly a
combinatorial rectangle. This includes the empty rectangle even when an input type is empty.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Definition 4.3 and the two-party observation, p. 56;
Fact 4.4, p. 57. -/
theorem two_cylinders_iff_rectangle {X Y : Type*} (S : Set (X × Y)) :
    (∃ C D : Set (X × Y), S = C ∩ D ∧
      (∀ x x' y, (x,y) ∈ C ↔ (x',y) ∈ C) ∧ (∀ x y y', (x,y) ∈ D ↔ (x,y') ∈ D)) ↔
      ∃ R : Rectangle X Y, R.points = S := by
  constructor
  · rintro ⟨C,D,rfl,hc,hd⟩
    refine ⟨(Prod.fst '' D, Prod.snd '' C), ?_⟩
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨⟨_,v⟩,hv,rfl⟩, ⟨⟨u,_⟩,hu,rfl⟩⟩
      exact ⟨(hc u _ _).mp hu, (hd _ v _).mp hv⟩
    · exact fun h => ⟨⟨(x,y),h.2,rfl⟩, ⟨(x,y),h.1,rfl⟩⟩
  · rintro ⟨R,rfl⟩
    exact ⟨Prod.snd ⁻¹' R.2, Prod.fst ⁻¹' R.1,
      Set.ext fun _ => and_comm, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end MathlibExt.Computability.CommunicationComplexity
