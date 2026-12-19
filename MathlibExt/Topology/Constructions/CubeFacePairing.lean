/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# The two opposite-face pairings of the cube

The first coordinate is periodic in both pairings. At the last seam the middle coordinate
is either unchanged or reversed. The product homeomorphisms are induced on representatives.
-/

public section

open Topology

namespace CubeFacePairing

abbrev Segment := Set.Icc (0 : ℝ) (0 + 1)
abbrev End := AddCircle.EndpointIdent (1 : ℝ) 0
abbrev low : Segment := ⟨0, by simp⟩
abbrev high : Segment := ⟨1, by simp⟩

private noncomputable def unitSegment : Segment ≃ₜ unitInterval :=
  Homeomorph.setCongr (congrArg (Set.Icc (0 : ℝ)) (zero_add 1))

noncomputable def reverse (x : Segment) : Segment :=
  unitSegment.symm (unitInterval.symm (unitSegment x))

lemma reverse_val (x : Segment) : (reverse x).1 = 1 - x.1 := by rfl

noncomputable abbrev reflect (twist : Bool) (x : Segment) : Segment :=
  if twist then reverse x else x

inductive ProductRel {X : Type*} (r : X → X → Prop) : Segment × X → Segment × X → Prop
  | ends (x y : Segment) (h : End x y) (v : X) : ProductRel r (x, v) (y, v)
  | side (x : Segment) {v w : X} (h : r v w) : ProductRel r (x, v) (x, w)

private noncomputable abbrev circle := (AddCircle.homeoIccQuot (1 : ℝ) 0).symm

private noncomputable def separate {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (r : X → X → Prop) : Quot (ProductRel r) ≃ₜ AddCircle (1 : ℝ) × Quot r := by
  let e := circle
  let forward := Quot.lift (r := ProductRel r)
    (fun p : Segment × X => (e (Quot.mk End p.1), Quot.mk r p.2))
    (fun _ _ h => by cases h with
      | ends _ _ h _ => exact Prod.ext (congrArg e (Quot.sound h)) rfl
      | side _ h => exact Prod.ext rfl (Quot.sound h))
  let join := Quot.lift₂ (fun x y => Quot.mk (ProductRel r) (x, y))
    (fun x _ _ h => Quot.sound (.side x h)) (fun a b y h => Quot.sound (.ends a b h y))
  let back := fun p : AddCircle (1 : ℝ) × Quot r => join (e.symm p.1) p.2
  have hb (x : Segment) (y : X) : back (e (Quot.mk _ x), Quot.mk r y) = Quot.mk _ (x, y) := by
    dsimp only [back, Prod.fst, Prod.snd]; rw [e.symm_apply_apply]; rfl
  refine ⟨⟨forward, back, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩; exact hb x y
  · rintro ⟨x, ⟨y⟩⟩; obtain ⟨⟨a⟩, rfl⟩ := e.surjective x
    rw [hb]
  · apply continuous_quot_lift
    exact (e.continuous.comp (continuous_quot_mk.comp continuous_fst)).prodMk
      (continuous_quot_mk.comp continuous_snd)
  · let q := e ∘ Quot.mk End
    have hq : IsQuotientMap q := e.isQuotientMap.comp isQuotientMap_quot_mk
    apply (hq.prodMap_prod (isQuotientMap_quot_mk (r := r))).continuous_iff.mpr
    convert (continuous_quot_mk (r := ProductRel r)) using 1
    exact funext fun p => hb p.1 p.2

inductive TwistedSquare : Segment × Segment → Segment × Segment → Prop
  | width (a b : Segment) (h : End a b) (z : Segment) : TwistedSquare (a, z) (b, z)
  | seam (y : Segment) : TwistedSquare (y, high) (reverse y, low)

def squareRel : Bool → Segment × Segment → Segment × Segment → Prop
  | false => ProductRel End
  | true => TwistedSquare

abbrev Surface (twist : Bool) := Quot (squareRel twist)
abbrev Space (twist : Bool) := Quot (ProductRel (squareRel twist))

/-- **Splitting off the common circle factor of the cube.** Identify opposite faces of a cube
by translation in the first two directions. At the last seam either preserve both remaining
coordinates or reverse the second. The quotient is a product of a circle and the square with
the induced edge identifications, respectively the torus square or the Klein bottle square.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143. -/
noncomputable def productHomeo (twist : Bool) : Space twist ≃ₜ AddCircle (1 : ℝ) × Surface twist :=
  separate (squareRel twist)

/-- **The untwisted cube quotient is a three-torus.** Gluing all three pairs of opposite
faces without reversing any parameter identifies the quotient with three circle factors.
Each coordinate of the cube gives the corresponding circle coordinate modulo one.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143. -/
noncomputable def torusHomeo : Space false ≃ₜ
    AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  (productHomeo false).trans ((Homeomorph.refl _).prodCongr
    ((separate End).trans ((Homeomorph.refl _).prodCongr circle)))

lemma torusHomeo_mk (x y z : Segment) : torusHomeo (Quot.mk _ (x, y, z)) =
    ((x.1 : AddCircle (1 : ℝ)), (y.1 : AddCircle (1 : ℝ)), (z.1 : AddCircle (1 : ℝ))) := by rfl

lemma productHomeo_mk (twist : Bool) (x y z : Segment) :
    productHomeo twist (Quot.mk _ (x, y, z)) =
      ((x.1 : AddCircle (1 : ℝ)), Quot.mk _ (y, z)) := by rfl

@[simp] lemma reverse_low : reverse low = high :=
  Subtype.ext (by rw [reverse_val]; norm_num [low, high])
@[simp] lemma reverse_high : reverse high = low :=
  Subtype.ext (by rw [reverse_val]; norm_num [low, high])
@[simp] lemma reverse_reverse (x : Segment) : reverse (reverse x) = x :=
  Subtype.ext (by rw [reverse_val, reverse_val, sub_sub_cancel])

abbrev point (t : Bool) (x y z : Segment) : Space t := Quot.mk _ (x, y, z)

private lemma ends : End low high := by
  convert (AddCircle.EndpointIdent.mk (p := (1 : ℝ)) (a := 0)) using 1
  exact Subtype.ext (by simp)

lemma first_seam (t : Bool) (y z : Segment) : point t high y z = point t low y z :=
  (Quot.sound (ProductRel.ends _ _ ends (y, z))).symm

lemma middle_seam (t : Bool) (x z : Segment) : point t x high z = point t x low z := by
  cases t
  · exact (Quot.sound (.side x (ProductRel.ends _ _ ends z))).symm
  · exact (Quot.sound (.side x (TwistedSquare.width _ _ ends z))).symm

lemma last_seam (t : Bool) (x y : Segment) : point t x y high = point t x (reflect t y) low := by
  cases t
  · exact (Quot.sound (.side x (ProductRel.side y ends))).symm
  · exact Quot.sound (.side x (TwistedSquare.seam y))

inductive Slot | lo | free | hi deriving DecidableEq

namespace Slot

def eval : Slot → Segment → Segment
  | lo, _ => low
  | free, x => x
  | hi, _ => high

def mark : Slot → Slot
  | hi => lo
  | s => s

end Slot

/-- **Parameters of the marked faces in the quotient cube.** An upper fixed coordinate
can be replaced by the lower endpoint. In the twisted cube, crossing the last seam also
reverses the parameter of the middle coordinate if that coordinate is free. Thus the same
rule describes the parametrizations of the faces, edges and vertices, not just their names.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.39, printed pp. 142–143, for the face pairing.
The formula for all marked coordinate faces is derived here. -/
theorem marked_face (t : Bool) (i j k : Slot) (x y z : Segment) :
    point t (i.eval x) (j.eval y) (k.eval z) = point t (i.mark.eval x)
      (j.mark.eval (reflect (t && (k == .hi)) y)) (k.mark.eval z) := by
  have hx (u v : Segment) : point t (i.eval x) u v = point t (i.mark.eval x) u v := by
    cases i <;> first | rfl | apply first_seam
  rw [hx]; cases k <;> cases j <;> cases t <;>
    simp only [Slot.eval, Slot.mark, beq_self_eq_true, Bool.and_self, Bool.false_and,
      Bool.true_and, reflect, Bool.false_eq_true, ↓reduceIte] <;>
    first | rfl | exact middle_seam .. | rw [last_seam]; rfl |
      rw [last_seam]; simp [reflect, middle_seam]

end CubeFacePairing
