/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.AddCircle
public import MathlibExt.Topology.Covering.DeckTransformations
public import Mathlib.Topology.Instances.AddCircle.Real
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A cyclic cover of the union of a circle and a pointed space

The base is the union of the two axes in the product of a circle with a pointed space.
This realizes the wedge for a closed basepoint. Upstairs there is one circle and one copy
of the pointed space at each $n$-torsion point. Rotation translates the attachment labels.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.G, Example 3G.2, printed p. 322.
-/

public noncomputable section

open Set Function Topology

namespace CyclicWedgeCover

variable {Y : Type*} [TopologicalSpace Y] (y₀ : Y) (n : ℕ) [NeZero n]

abbrev base : Set (UnitAddCircle × Y) := {z | z.1 = 0 ∨ z.2 = y₀}

abbrev total : Set (UnitAddCircle × Y) :=
  (Prod.map (n • · : UnitAddCircle → UnitAddCircle) id) ⁻¹' base y₀

/-- **Circle cover with an attachment at every sheet.** Take the union of a circle and
a pointed space $Y$ along their basepoints, in the product model. For $n>0$ the projection
from the subspace consisting of the circle and a copy of $Y$ over each $n$-torsion point
multiplies the circle coordinate by $n$ and preserves the $Y$ coordinate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for a sphere of dimension at
least two. The pointed-space model is derived here. -/
abbrev projection : total y₀ n → base y₀ := (base y₀).restrictPreimage (Prod.map (n • ·) id)

/-- **The projection of the attached circle is a covering map.** For $n>0$ multiply the
circle coordinate by $n$ and keep the second coordinate in the pointed space $Y$. Restrict
the target to the union of the coordinate axes and the source to its full inverse image.
The resulting projection is a covering map, including at the attachment point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the circle with a sphere
attached. The general pointed-space construction is derived here. -/
theorem covering : IsCoveringMap (projection y₀ n) :=
  ((AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap.prodMap
    (Homeomorph.refl Y).isCoveringMap).restrictPreimage _

private lemma turn_mem (i : ZMod n) : n • ZMod.toAddCircle i = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

private lemma exists_turn (c : UnitAddCircle) (hc : n • c = 0) :
    ∃ i : ZMod n, ZMod.toAddCircle i = c := by
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hc
  refine ⟨m, ?_⟩
  rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using he

abbrev circlePoint (c : UnitAddCircle) : total y₀ n := ⟨(c, y₀), Or.inr rfl⟩
def attached (i : ZMod n) (y : Y) : total y₀ n := ⟨(ZMod.toAddCircle i, y), Or.inl (turn_mem n i)⟩

omit [TopologicalSpace Y] in
lemma attached_injective (y : Y) : Function.Injective (fun i => attached y₀ n i y) := by
  intro i j h; exact ZMod.toAddCircle_injective n (congrArg (fun z : total y₀ n => z.val.1) h)

abbrev baseCircle (c : UnitAddCircle) : base y₀ := ⟨(c, y₀), Or.inr rfl⟩
abbrev baseAttachment (y : Y) : base y₀ := ⟨(0, y), Or.inl rfl⟩

omit [TopologicalSpace Y] in
lemma projection_attached (i : ZMod n) (y : Y) : projection y₀ n (attached y₀ n i y) =
    baseAttachment y₀ y := Subtype.ext (Prod.ext (turn_mem n i) rfl)

/-- **Wedge property of the two axes.** Suppose the basepoint of $Y$ is closed. A pair of
continuous maps from the circle and $Y$ to a space $Z$ agreeing at the basepoints extends
uniquely to a continuous map on the union of the two axes in the product.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the circle–sphere wedge.
The universal property of this subspace model is derived here. -/
theorem base_gluing {Z : Type*} [TopologicalSpace Z] (hc : IsClosed ({y₀} : Set Y))
    (f : C(UnitAddCircle, Z)) (g : C(Y, Z)) (h : f 0 = g y₀) : ∃! u : C(base y₀, Z),
    (∀ c, u (baseCircle y₀ c) = f c) ∧ (∀ y, u (baseAttachment y₀ y) = g y) := by
  classical
  let u (z : base y₀) := if z.val.1 = 0 then g z.val.2 else f z.val.1
  let A : Set (base y₀) := {z | z.val.2 = y₀}
  let B : Set (base y₀) := {z | z.val.1 = 0}
  have huv : A ∪ B = univ := Set.eq_univ_of_forall fun z => z.property.symm
  have ha : ContinuousOn u A := (f.continuous.comp (continuous_fst.comp continuous_subtype_val))
    |>.continuousOn.congr fun z (hz : z.val.2 = y₀) => by
      dsimp [u]; split_ifs with he
      · rw [he, hz, h]
      · rfl
  have hb : ContinuousOn u B := (g.continuous.comp (continuous_snd.comp continuous_subtype_val))
    |>.continuousOn.congr fun z (hz : z.val.1 = 0) => ite_eq_left hz
  have hu : Continuous u := by
    rw [← continuousOn_univ, ← huv]
    exact ha.union_of_isClosed hb (hc.preimage (continuous_snd.comp continuous_subtype_val))
      (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val))
  refine ⟨⟨u, hu⟩, ⟨fun c => ?_, fun y => ite_eq_left rfl⟩, ?_⟩
  · change (if c = 0 then g y₀ else f c) = f c
    split_ifs with e
    · rw [e, h]
    · rfl
  · intro w hw; ext z
    rcases z with ⟨⟨c, y⟩, hz⟩; rcases hz with hc | hy
    · change c = 0 at hc; subst c; exact (hw.2 y).trans (ite_eq_left rfl).symm
    · change y = y₀ at hy; subst y₀; rw [show w ⟨(c, y), _⟩ = f c from hw.1 c]
      change f c = if c = 0 then g y else f c
      split_ifs with e
      · rw [e, h]
      · rfl

/-- **The oriented lifts of the circle edge.** The edge out of sheet $i$ runs from the
point $i/n$ to $(i+1)/n$ along the covering circle. At parameter $t$ its first coordinate
is $i/n+t/n$ modulo one, and its second coordinate is the basepoint of the attachment.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the equally spaced
attachments of the covering circle. The parameterized lifts are derived here. -/
def edge (i : ZMod n) : Path (circlePoint y₀ n (ZMod.toAddCircle i))
    (circlePoint y₀ n (ZMod.toAddCircle (i + 1))) where
  toFun t := circlePoint y₀ n (ZMod.toAddCircle i + ((t.val / n : ℝ) : UnitAddCircle))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    have e : ZMod.toAddCircle (1 : ZMod n) = ((1 / n : ℝ) : UnitAddCircle) := by
      simpa only [Nat.cast_one] using ZMod.toAddCircle_natCast (N := n) 1
    simp only [Set.Icc.coe_one, map_add, e]

lemma projection_edge (i : ZMod n) (t : unitInterval) : projection y₀ n (edge y₀ n i t) =
    baseCircle y₀ (t.val : UnitAddCircle) := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  change n • (ZMod.toAddCircle i + ((t.val / n : ℝ) : UnitAddCircle)) = _
  rw [nsmul_add, turn_mem, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

private def rotateHomeo (i : ZMod n) : total y₀ n ≃ₜ total y₀ n where
  toFun z := ⟨(ZMod.toAddCircle i + z.val.1, z.val.2), by
    change n • (ZMod.toAddCircle i + z.val.1) = 0 ∨ z.val.2 = y₀
    rw [nsmul_add, turn_mem, zero_add]; exact z.property⟩
  invFun z := ⟨(-ZMod.toAddCircle i + z.val.1, z.val.2), by
    change n • (-ZMod.toAddCircle i + z.val.1) = 0 ∨ z.val.2 = y₀
    rw [nsmul_add, neg_nsmul, turn_mem, neg_zero, zero_add]; exact z.property⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Deck rotations on the cyclically attached circle.** Translation by $i/n$ around the
circle, with the identity on the attached space coordinate, is a deck transformation of the
$n$-sheet projection. It carries attachment $j$ to attachment $i+j$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the sphere attachments.
The statement for pointed spaces is derived here. -/
def rotate (i : ZMod n) : deck (projection y₀ n) :=
  ⟨rotateHomeo y₀ n i, funext fun z => Subtype.ext <| Prod.ext
    (by change n • (ZMod.toAddCircle i + _) = _; rw [nsmul_add, turn_mem, zero_add]; rfl) rfl⟩

lemma rotate_attached (i j : ZMod n) (y : Y) :
    rotate y₀ n i • attached y₀ n j y = attached y₀ n (i + j) y := by
  apply Subtype.ext; exact Prod.ext (map_add ZMod.toAddCircle i j).symm rfl

lemma rotate_circlePoint (i : ZMod n) (c : UnitAddCircle) :
    rotate y₀ n i • circlePoint y₀ n c = circlePoint y₀ n (ZMod.toAddCircle i + c) := by
  unfold rotate rotateHomeo; rfl

lemma rotate_edge (i j : ZMod n) (t : unitInterval) :
    rotate y₀ n i • edge y₀ n j t = edge y₀ n (i + j) t := by
  apply Subtype.ext; refine Prod.ext ?_ rfl
  change ZMod.toAddCircle i + (ZMod.toAddCircle j + _) = ZMod.toAddCircle (i + j) + _
  rw [map_add, add_assoc]

private lemma fiber_rotate (a b : total y₀ n) (h : projection y₀ n a = projection y₀ n b) :
    ∃! i : ZMod n, rotate y₀ n i • a = b := by
  have h₁ : n • a.val.1 = n • b.val.1 := congrArg (fun w : base y₀ => w.val.1) h
  have h₂ : a.val.2 = b.val.2 := congrArg (fun w : base y₀ => w.val.2) h
  obtain ⟨i, hi⟩ := exists_turn n (b.val.1 - a.val.1) (by rw [nsmul_sub, ← h₁, sub_self])
  refine ⟨i, Subtype.ext (Prod.ext ?_ h₂), ?_⟩
  · change ZMod.toAddCircle i + _ = _
    rw [hi, sub_add_cancel]
  intro j hj
  apply ZMod.toAddCircle_injective n
  have e : ZMod.toAddCircle j + a.val.1 = b.val.1 := congrArg (fun v : total y₀ n => v.val.1) hj
  exact (eq_sub_of_add_eq e).trans hi.symm

omit [TopologicalSpace Y] in
private lemma surjective_projection : Surjective (projection y₀ n) := by
  rintro ⟨⟨c, y⟩, h⟩
  obtain ⟨s, hs⟩ := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).surjective c
  change n • s = c at hs
  exact ⟨⟨(s, y), by change n • s = 0 ∨ y = y₀; rw [hs]; exact h⟩, Subtype.ext (Prod.ext hs rfl)⟩

/-- **Number of sheets of the circle with attachments.** For the projection from the circle
with copies of a pointed space attached over the $n$ equally spaced torsion points to the
circle with one such attachment, every fiber has exactly $n$ points, including the fiber
over the common attachment point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for sphere attachments.
The fiber count for any pointed space is derived here. -/
theorem sheets (x : base y₀) : Nat.card ((projection y₀ n) ⁻¹' {x}) = n := by
  obtain ⟨a, ha⟩ := surjective_projection y₀ n x
  let f (i : ZMod n) : (projection y₀ n) ⁻¹' {x} :=
    ⟨rotate y₀ n i • a, (deck.proj_smul (rotate y₀ n i) a).trans ha⟩
  have hf : Bijective f := by
    constructor
    · intro i j hij; apply ZMod.toAddCircle_injective n
      exact add_right_cancel (congrArg (fun w : (projection y₀ n) ⁻¹' {x} => w.val.val.1) hij)
    · intro b; obtain ⟨i, hi, _⟩ := fiber_rotate y₀ n a b.val (ha.trans b.property.symm)
      exact ⟨i, Subtype.ext hi⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (Nat.card_zmod n)

omit [NeZero n] in
private theorem circle_continuous : Continuous (circlePoint y₀ n) := by fun_prop

private theorem attached_continuous (i : ZMod n) : Continuous (attached y₀ n i) := by
  unfold attached; fun_prop

private lemma joined_center [PathConnectedSpace Y] (z : total y₀ n) :
    Joined (circlePoint y₀ n 0) z := by
  obtain ⟨⟨c, y⟩, hz⟩ := z
  have hc (q : UnitAddCircle) :=
    (PathConnectedSpace.joined (0 : UnitAddCircle) q).map (circle_continuous y₀ n)
  rcases hz with h | h
  · obtain ⟨i, hi⟩ := exists_turn n c h
    subst c
    exact (hc (ZMod.toAddCircle i)).trans
      ((PathConnectedSpace.joined y₀ y).map (attached_continuous y₀ n i))
  · change y = y₀ at h; subst y; exact hc c

/-- **All deck transformations of the circle with connected attachments.** If the attached
pointed space is path-connected, the full deck group of the $n$-sheet projection consists
of the $n$ rotations by multiples of $1/n$. Each rotation preserves the coordinates inside
the attached copies. Composition adds rotation indices modulo $n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for spheres of dimension at
least two. The general path-connected case is derived here. -/
def deckEquiv [PathConnectedSpace Y] : Multiplicative (ZMod n) ≃* deck (projection y₀ n) := by
  let f : Multiplicative (ZMod n) →* deck (projection y₀ n) := {
    toFun := fun i => rotate y₀ n i.toAdd
    map_one' := Subtype.ext (Homeomorph.ext fun z => Subtype.ext <| Prod.ext
      (by change ZMod.toAddCircle 0 + _ = _; rw [map_zero, zero_add]; rfl) rfl)
    map_mul' := fun i j => Subtype.ext (Homeomorph.ext fun z => Subtype.ext <| Prod.ext
      (by change ZMod.toAddCircle (i.toAdd + j.toAdd) + _ =
            ZMod.toAddCircle i.toAdd + (ZMod.toAddCircle j.toAdd + _)
          rw [map_add, add_assoc]) rfl) }
  let a := circlePoint y₀ n 0
  have : PathConnectedSpace (total y₀ n) := (pathConnectedSpace_iff _).mpr
    ⟨⟨a⟩, fun z w => (joined_center y₀ n z).symm.trans (joined_center y₀ n w)⟩
  apply MulEquiv.ofBijective f
  constructor
  · intro i j hij
    have e := congrArg (fun g : deck (projection y₀ n) => ((g • a).val.1)) hij
    change ZMod.toAddCircle i.toAdd + 0 = ZMod.toAddCircle j.toAdd + 0 at e
    exact congrArg Multiplicative.ofAdd (ZMod.toAddCircle_injective n (add_right_cancel e))
  · intro g
    obtain ⟨i, hi, _⟩ := fiber_rotate y₀ n a (g • a) (deck.proj_smul g a).symm
    exact ⟨Multiplicative.ofAdd i, (covering y₀ n).deck_eq_of_smul_eq hi⟩

lemma deckEquiv_apply [PathConnectedSpace Y] (i : ZMod n) :
    deckEquiv y₀ n (Multiplicative.ofAdd i) = rotate y₀ n i := by unfold deckEquiv; rfl

end CyclicWedgeCover
