/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FishburnIntervalOrders
public import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionDefs

/-! The one-coordinate cases of the interval-dimension feasibility predicates. -/

namespace SimpleGraph.FishburnIntervalOrders
open Finset Function
open MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
variable {V : Type*} {r : V → V → Prop}

/-- **The library's at-most-one interval dimension is exactly interval order.**
The existing definition allows a family of zero orders. For a strict relation on
a nonempty carrier that case is impossible, since the empty intersection would
contain every reflexive pair. The empty carrier is also handled.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3); specialization of the existing interval-dimension definition to one coordinate. -/
public theorem dimension_one_iff {n : ℕ} (r : Fin n → Fin n → Prop) [IsStrictOrder (Fin n) r] :
    HasIntervalDimensionAtMost r 1 ↔ Free r := by
  constructor
  · rintro ⟨k, le, l, h, well, rep⟩; cases k with
    | zero =>
      rintro ⟨a, b, c, d, _⟩
      exact (Std.Irrefl.irrefl a : ¬r a a) ((rep a a).mpr (fun j => j.elim0))
    | succ k =>
      have eq : k = 0 := by omega
      subst k
      apply (fishburn r).mp
      refine ⟨l 0, h 0, well 0, ?_⟩; intro x y
      refine (rep x y).trans ⟨fun all => all 0, ?_⟩
      intro one j; have eq : j = 0 := Fin.ext (by omega); simpa [eq] using one
  · intro free; obtain ⟨l, h, rep⟩ := (fishburn r).mpr free
    exact ⟨1, le_rfl, fun _ => l, fun _ => h, fun _ => rep.1, fun x y => (rep.2 x y).trans
      ⟨fun lt _ => lt, fun all => all 0⟩⟩

/-- **Dimension-one graph recognition in the existing feasibility vocabulary.**
On labeled `Fin n` graphs the dimension-at-most-one predicate recognizes precisely
ordinary interval graphs. This does not classify recognition for dimension three
or more.

Source: Fiori-Carones–Marcone, [§1, p. 1 and Thm. 4.5, p. 9](https://arxiv.org/pdf/2101.09111v2#page=9); dimension-one bridge derived here. -/
public theorem graph_dimension_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsCocomparabilityGraphOfIntervalDimensionAtMost G 1 ↔ IsInterval G := by
  rw [gilmore_hoffman]; constructor
  · rintro ⟨r, strict, cover, dim⟩
    let _ := strict
    have ori : Gᶜ.IsTransitiveOrientation r := (isTransitiveOrientation_iff ..).mpr ⟨cover, fun
      {_ _ _} a b => IsTrans.trans _ _ _ a b⟩
    exact ⟨⟨r, ori⟩, (free_iff_no_square ori).mp ((dimension_one_iff r).mp dim)⟩
  · rintro ⟨⟨r, ori⟩, no⟩; have ⟨cov, trn⟩ := (isTransitiveOrientation_iff _ _).mp ori
    let inst : IsStrictOrder (Fin n) r :=
      { irrefl := fun x a => (Gᶜ.loopless.irrefl x) ((cov x x).mpr (.inl a))
        trans := fun _ _ _ a b => trn a b }
    exact ⟨r, inst, cov, (dimension_one_iff r).mpr ((free_iff_no_square ori).mpr no)⟩


end SimpleGraph.FishburnIntervalOrders
