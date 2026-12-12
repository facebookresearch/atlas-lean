/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Algebra.Rat
import MathlibExt.Topology.Covering.DeckTransformations
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.CyclicWedge
import MathlibExt.Topology.Covering.NumberOfSheets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Two nonnormal covers of a Klein bottle

Use a rectangular torus with horizontal period one and vertical period two. Dividing by the
free glide $(x,y)\mapsto(-x,y+1)$ gives the Klein bottle. Horizontal tripling descends to a
self-cover. Shearing the tripled torus before projecting gives a different, six-sheeted
cover whose total space is the torus. In each case a specific loop has both a closed lift
and a nonclosed lift, so the deck group does not act transitively on the marked fiber.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s
  online edition, §1.3, Exercise 20, printed p. 81, poses the two constructions. Example 1.42,
  printed p. 74, describes the translation and glide-reflection model; Proposition 1.39(a),
  printed p. 71, compares normality with the image subgroup. The two maps and the computed
  lift endpoints below are derived here.
-/

noncomputable section

open Set Function Topology FundamentalGroup
open scoped unitInterval

namespace KleinCover

local notation "A" => AddCircle (1 : ℝ)
local notation "B" => AddCircle (2 : ℝ)
local notation "T" => (A × B)
local notation "G" => Multiplicative (ZMod 2)

private instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
private abbrev sh : B := ((1 : ℝ) : B)
private def flip (z : T) : T := (-z.1, z.2 + sh)
private lemma sh2 : sh + sh = 0 := by
  rw [← AddCircle.coe_add, show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]
private lemma shne : sh ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 : ℝ)).mp h
  rw [zsmul_eq_mul] at hn
  have : n * 2 = (1 : ℤ) := by exact_mod_cast hn
  omega
private lemma ff (z : T) : flip (flip z) = z := Prod.ext (neg_neg _) (by
  change z.2 + sh + sh = z.2; rw [add_assoc, sh2, add_zero])
private lemma shift_ne (y : B) : y + sh ≠ y := fun h ↦ shne (add_eq_left.mp h)
private lemma fne (z : T) : flip z ≠ z := fun h ↦ shift_ne z.2 (congrArg Prod.snd h)

/-- **A glide involution on the torus with periods one and two.**

On the rectangular torus with horizontal period one and vertical period two, the nonidentity
element of the group of order two sends $(x,y)$ to $(-x,y+1)$. The horizontal reflection and
vertical unit translation together have no fixed point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, describes the horizontal translations and vertical glide reflections giving this
model. -/
@[instance_reducible] public def glideAction : MulAction G T where
  smul g v := if g.toAdd = 0 then v else flip v
  one_smul _ := rfl
  mul_smul g h v := by
    let z := if h.toAdd = 0 then v else flip v
    change (if g.toAdd + h.toAdd = 0 then v else flip v) = (if g.toAdd = 0 then z else flip z)
    have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases₂ g.toAdd with hg | hg <;> rcases cases₂ h.toAdd with hh | hh <;>
      simp [z, hg, hh, ff, show (1 : ZMod 2) + 1 = 0 by decide]

attribute [local instance] glideAction

private instance ac : ContinuousConstSMul G T := ⟨fun g ↦ by
  change Continuous fun z : T ↦ if g.toAdd = 0 then z else flip z
  by_cases h : g.toAdd = 0
  · simp only [h, ite_true]; exact continuous_id
  · simp only [h, ite_false]; unfold flip; fun_prop⟩
private instance af : IsCancelSMul G T where
  right_cancel' g h z eq := by
    change (if g.toAdd = 0 then z else flip z) = (if h.toAdd = 0 then z else flip z) at eq
    apply Multiplicative.toAdd.injective
    have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases₂ g.toAdd with hg | hg <;> rcases cases₂ h.toAdd with hh | hh <;>
      simp_all [fne, Ne.symm (fne z)]

/-- **The Klein bottle as a glide quotient of the rectangular torus.**

Identify $(x,y)$ with $(-x,y+1)$ on the torus whose coordinates are real modulo one and modulo
two, respectively. The orbit space has the quotient topology. It is the Klein bottle model used
for both covers.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, identifies the orbit space of the glide and translations as the Klein bottle. -/
public abbrev Bottle := MulAction.orbitRel.Quotient G T

/-- **The standard rectangular-torus projection onto the Klein bottle.**

The point $(x,y)$ on the horizontal-period-one, vertical-period-two torus maps to its glide
orbit. This is the standard double-cover projection, not the nonnormal torus cover constructed by
precomposing it with a skew map.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, gives the torus double covering arising from the translation subgroup. -/
public abbrev point (z : T) : Bottle := Quotient.mk _ z

private lemma baseCover : IsQuotientCoveringMap point G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **Two rectangular representatives of the same Klein bottle point.**

Two points of the rectangular torus give the same Klein bottle point exactly when they agree or
one is obtained from the other by $(x,y)\mapsto(-x,y+1)$, with horizontal period one and vertical
period two.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, gives the translation and glide-reflection identifications. This test uses their
rectangular-torus coordinates. -/
public theorem point_eq_iff (u v : T) : point u = point v ↔
    u = v ∨ u = (-v.1, v.2 + ((1 : ℝ) : B)) := by
  constructor
  · intro h; obtain ⟨g, hg⟩ := Quotient.exact h
    change (if g.toAdd = 0 then v else flip v) = u at hg
    by_cases he : g.toAdd = 0
    · left; simpa [he] using hg.symm
    · right; change u = flip v; simpa [he] using hg.symm
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨Multiplicative.ofAdd (1 : ZMod 2), rfl⟩

private def hmul (z : T) : T := (3 • z.1, z.2)
private lemma hc : IsCoveringMap hmul :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 3).isCoveringMap.prodMap
    (Homeomorph.refl B).isCoveringMap
private lemma commute (z : T) : hmul (flip z) = flip (hmul z) := Prod.ext (smul_neg ..) rfl

/-- **A horizontal tripling self-map of the Klein bottle.**

On the glide quotient of the rectangular torus, multiply the horizontal coordinate by three
without changing the vertical coordinate. Horizontal tripling commutes with the glide and so
defines a self-map on the Klein bottle.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The concrete
horizontal tripling descends in the model of Example 1.42, printed p. 74, and is derived here. -/
public def selfMap : Bottle → Bottle := Quotient.lift (point ∘ hmul) (by
  intro a b eq; rcases (point_eq_iff a b).mp (Quotient.sound eq) with rfl | rfl
  · rfl
  · apply (point_eq_iff ..).mpr; exact Or.inr (commute b))

/-- **The Klein bottle self-map on rectangular representatives.**

The self-map sends the class of $(x,y)$ to the class of $(3x,y)$, where $x$ is taken modulo one,
$y$ modulo two, and the common glide identifies $(x,y)$ with $(-x,y+1)$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The formula on
representatives of the glide model of Example 1.42, p. 74, is derived here. -/
public theorem selfMap_point (z : T) : selfMap (point z) = point (3 • z.1, z.2) := by rfl

/-- **Horizontal tripling is a covering of the Klein bottle by itself.**

The map on the Klein bottle induced by $(x,y)\mapsto(3x,y)$ in rectangular glide coordinates is a
covering. Both the domain and the target use the same quotient and topology.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The covering
verification for this choice of self-map is derived here from the glide model in Example 1.42, p.
74. -/
public theorem self_covering : IsCoveringMap selfMap := by
  have hc₁ : IsLocalHomeomorph (selfMap ∘ point) :=
    baseCover.isCoveringMap.isLocalHomeomorph.comp hc.isLocalHomeomorph
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  have h := (hc₁.isLocalHomeomorphOn (s := Set.univ)).of_comp_right
    baseCover.isCoveringMap.isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, baseCover.surjective.range_eq] at h
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr h

private def red : B →+ A := QuotientAddGroup.lift _
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (by
    apply AddSubgroup.zmultiples_le.mpr; apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨2, by norm_num⟩)
private lemma cred : Continuous red := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous
private def shear : T ≃ₜ T where
  toFun z := (z.1 + red z.2, z.2)
  invFun z := (z.1 - red z.2, z.2)
  left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ := Prod.ext (sub_add_cancel ..) rfl
  continuous_toFun := (continuous_fst.add (cred.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (cred.comp continuous_snd)).prodMk continuous_snd

/-- **A skew torus map into the Klein bottle.**

On the torus with periods one and two, triple the horizontal coordinate and add the vertical
coordinate reduced modulo one, then pass to the Klein bottle quotient. The shear matters: the map
is not merely the standard torus double cover.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, gives the standard torus double cover; the skew construction here answers the
separate nonnormal-cover exercise. -/
public def skewMap : T → Bottle := point ∘ shear ∘ hmul

/-- **Real coordinates of the skew torus cover of the Klein bottle.**

A real pair $(x,y)$, taken modulo the periods $(1,2)$ in the source, projects to the Klein bottle
point represented by $(3x+y,y)$. Coordinates in the target use the same periods followed by the
glide identification.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The real
representative formula for this choice of cover is derived here. -/
public theorem skewMap_real (x y : ℝ) : skewMap ((x : A), (y : B)) =
    point (((3 * x + y : ℝ) : A), (y : B)) := by
  apply congrArg point; apply Prod.ext
  · change 3 • (x : A) + (y : A) = _
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]; norm_num
  · rfl

/-- **The skew map gives a torus covering of the Klein bottle.**

The map induced by $(x,y)\mapsto(3x+y,y)$ from the rectangular torus into the glide quotient is a
covering. The domain is a torus, not another copy of the Klein bottle.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The skew covering
structure is derived here using the standard double projection in Example 1.42, printed p. 74. -/
public theorem skew_covering : IsCoveringMap skewMap := isLocalHomeomorph_iff_isCoveringMap.mp
  (baseCover.isCoveringMap.isLocalHomeomorph.comp
    (shear.isLocalHomeomorph.comp hc.isLocalHomeomorph))

local notation "F" x => {a : A // 3 • a = x}

private lemma three (x : A) : Nat.card (F x) = 3 := by
  let v := CyclicWedgeCover.baseCircle () x
  let P := CyclicWedgeCover.projection () 3
  let e : (F x) ≃ (P ⁻¹' {v}) := {
    toFun z := ⟨CyclicWedgeCover.circlePoint () 3 z.val, Subtype.ext (Prod.ext z.property rfl)⟩
    invFun z := ⟨z.val.val.1, congrArg (fun w : CyclicWedgeCover.base () ↦ w.val.1) z.property⟩
    left_inv _ := rfl
    right_inv _ := Subtype.ext (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))) }
  exact (Nat.card_congr e).trans (CyclicWedgeCover.sheets () 3 v)

/-- **Three horizontal roots label a self-cover fiber of the Klein bottle.**

Fix a rectangular torus representative $(x,y)$ for a point of the Klein bottle. In the horizontal
tripling self-cover the sheets are in bijection with the solutions of $3a=x$ in the horizontal
circle. The chosen representative fixes which vertical coordinate is used.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The fiber
coordinates for the particular self-cover are derived here. -/
public def selfLabels (z : T) : (F z.1) ≃ selfMap ⁻¹' {point z} := by
  let lab (a : F z.1) : selfMap ⁻¹' {point z} := ⟨point (a.val, z.2),
    congrArg point (Prod.ext a.property rfl : hmul (a.val, z.2) = z)⟩
  refine Equiv.ofBijective lab ⟨?_, ?_⟩
  · intro a b h; rcases (point_eq_iff ..).mp (congrArg Subtype.val h) with hh | hh
    · exact Subtype.ext (congrArg Prod.fst hh)
    · exact False.elim (shift_ne z.2 (congrArg Prod.snd hh).symm)
  · rintro ⟨v, hv⟩; obtain ⟨w, rfl⟩ := Quotient.mk_surjective v
    rcases (point_eq_iff (hmul w) z).mp hv with hh | hh
    · exact ⟨⟨w.1, congrArg Prod.fst hh⟩, Subtype.ext (congrArg point
        (Prod.ext rfl (congrArg Prod.snd hh).symm))⟩
    · refine ⟨⟨-w.1, ?_⟩, Subtype.ext ((point_eq_iff ..).mpr (Or.inr ?_))⟩
      · rw [smul_neg, show 3 • w.1 = -z.1 from congrArg Prod.fst hh, neg_neg]
      · refine Prod.ext rfl ?_; change z.2 = w.2 + sh
        rw [show w.2 = z.2 + sh from congrArg Prod.snd hh, add_assoc, sh2, add_zero]

/-- **The sheet with a specified horizontal root in the Klein bottle self-cover.**

If $3a=x$ in the horizontal circle, the sheet labeled by $a$ over the Klein bottle point
represented by $(x,y)$ is the class of $(a,y)$ in the domain Klein bottle.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The normalization of
the individual sheets is derived here. -/
public theorem selfLabels_apply (z : T) (a : F z.1) :
    (selfLabels z a).val = point (a.val, z.2) := by rfl

/-- **The nonnormal horizontal tripling self-cover has three sheets.**

Every point of the Klein bottle has exactly three preimages under the self-cover induced by
$(x,y)\mapsto(3x,y)$. The sheet count is independent of the glide representative.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The degree of this
explicit map is derived here, not specified by the exercise. -/
public theorem self_card (b : Bottle) : Nat.card (selfMap ⁻¹' {b}) = 3 := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  exact (Nat.card_congr (selfLabels z).symm).trans (three _)

private lemma redShift : red sh = 0 := by change ((1 : ℝ) : A) = 0; exact AddCircle.coe_period _

/-- **Two heights and three horizontal roots label the marked skew fiber.**

Over the class of the origin in the Klein bottle, the sheets of the skew torus cover correspond
to a horizontal solution of $3a=0$ modulo one and one of two heights. The heights are zero and
one in the vertical circle of period two.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The six marked
sheets and their labels are derived here. -/
public def skewLabels : ((F 0) × Bool) ≃ skewMap ⁻¹' {point 0} := by
  let lab (v : (F 0) × Bool) : skewMap ⁻¹' {point 0} :=
    ⟨(v.1.val, if v.2 then sh else 0), by
      rcases v with ⟨a, b⟩; cases b
      · apply (point_eq_iff ..).mpr; left
        exact Prod.ext (by change 3 • a.val + red 0 = 0; rw [a.property, map_zero, add_zero]) rfl
      · apply (point_eq_iff ..).mpr; right; apply Prod.ext
        · change 3 • a.val + red sh = -(0 : A); rw [a.property, redShift, neg_zero, add_zero]
        · change sh = 0 + sh; rw [zero_add]⟩
  refine Equiv.ofBijective lab ⟨?_, ?_⟩
  · rintro ⟨a, c⟩ ⟨b, d⟩ h
    have h₁ := congrArg (fun z : skewMap ⁻¹' {point 0} ↦ z.val.1) h
    have h₂ := congrArg (fun z : skewMap ⁻¹' {point 0} ↦ z.val.2) h
    refine Prod.ext (Subtype.ext h₁) ?_
    change (if c then sh else 0) = (if d then sh else 0) at h₂
    cases c <;> cases d
    · rfl
    · exact False.elim (shne h₂.symm)
    · exact False.elim (shne h₂)
    · rfl
  · rintro ⟨⟨x, y⟩, hv⟩; rcases (point_eq_iff ((shear ∘ hmul) (x, y)) 0).mp hv with hh | hh
    · have hy : y = 0 := congrArg Prod.snd hh; subst y
      have hx : 3 • x + red 0 = 0 := congrArg Prod.fst hh
      exact ⟨(⟨x, by simpa using hx⟩, false), rfl⟩
    · have hy : y = 0 + sh := congrArg Prod.snd hh; rw [zero_add] at hy; subst y
      have hx : 3 • x + red sh = -(0 : A) := congrArg Prod.fst hh
      exact ⟨(⟨x, by simpa [redShift] using hx⟩, true), rfl⟩

/-- **The two-height labels are actual points of the covering torus.**

In the skew cover over the origin, a horizontal third-root label $a$ and lower or upper height
give the torus point $(a,0)$ or $(a,1)$ respectively. These are distinct heights modulo two.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The formula on
representatives of the marked fiber is derived here. -/
public theorem skewLabels_apply (a : F 0) (b : Bool) :
    (skewLabels (a, b)).val = (a.val, if b then ((1 : ℝ) : B) else 0) := by rfl

/-- **The nonnormal skew torus covering of the Klein bottle has six sheets.**

Every point of the Klein bottle has exactly six preimages under the torus cover induced by
$(x,y)\mapsto(3x+y,y)$. This includes points away from the marked origin.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The six-sheet count
for this explicit map is derived here. -/
public theorem skew_card (b : Bottle) : Nat.card (skewMap ⁻¹' {b}) = 6 := by
  have hh := skew_covering.cardinalMk_fiber_eq b (point 0)
  rw [show Nat.card (skewMap ⁻¹' {b}) = Nat.card (skewMap ⁻¹' {point 0}) from
    congrArg Cardinal.toNat hh, Nat.card_congr skewLabels.symm, Nat.card_prod, three,
    Nat.card_eq_fintype_card]; decide

private abbrev H (t : ℝ) := (↑t : A)
private abbrev V (t : ℝ) := (↑t : B)
private lemma red_real (y : ℝ) : red (V y) = H y := rfl

/-- **The vertical glide loop in the Klein bottle.**

The path represented by $(0,t)$ for $0\leq t\leq1$ starts and ends at the same Klein bottle
point. Its representatives at the two ends have different heights in the rectangular torus.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Example 1.42,
printed p. 74, gives the glide identification; the parametrized test loop is used here. -/
@[expose] public def vertical : Path (point 0) (point 0) where
  toFun t := point (0, (t.val : B))
  continuous_toFun := continuous_quotient_mk'.comp (by fun_prop)
  source' := by apply congrArg point; exact Prod.ext rfl (AddCircle.coe_zero _)
  target' := (point_eq_iff ..).mpr (Or.inr (Prod.ext (neg_zero : -(0 : A) = 0).symm
    (zero_add _).symm))
/-- **The vertical glide loop negates the three self-cover sheet labels.**

Lift the loop represented by $(0,t)$ under the Klein bottle self-cover $(x,y)\mapsto(3x,y)$.
Starting at the sheet labeled by $a$ with $3a=0$, the final label is $-a$. Thus zero is fixed,
while the two nonzero horizontal third-turns are interchanged.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The transport
calculation for this loop is derived here. -/
public theorem self_motion (a : F 0) : self_covering.monodromy (.mk vertical) (selfLabels 0 a) =
    selfLabels 0 ⟨-a.val, by change 3 • (-a.val) = 0; rw [smul_neg, a.property, neg_zero]⟩ := by
  let l : C(I, Bottle) := ⟨fun t ↦ point (a.val, V t.val), baseCover.continuous.comp (by fun_prop)⟩
  have hl : selfMap ∘ l = vertical := funext fun t ↦ congrArg point (Prod.ext a.property rfl)
  have hz : l 0 = (selfLabels 0 a).val := by
    change point (a.val, V 0) = point (a.val, 0); rw [show V 0 = 0 from AddCircle.coe_zero _]
  apply Subtype.ext
  refine (self_covering.monodromy_eq_apply_one (γ := vertical) (e := selfLabels 0 a) (Γ := l)
    hl hz).trans ?_
  apply (point_eq_iff ..).mpr
  right; exact Prod.ext (neg_neg _).symm (zero_add _).symm

/-- **A sloping loop used to distinguish the two levels of the torus cover.**

The path of Klein bottle points represented by $(2t,2t)$ for $0\leq t\leq1$ is a loop at the
class of the origin, since its final displacement is a horizontal period twice and a vertical
period once.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The choice of
sloping test loop and its normalization are derived here. -/
@[expose] public def slopeLoop : Path (point 0) (point 0) where
  toFun t := point (((2 * t.val : ℝ) : A), ((2 * t.val : ℝ) : B))
  continuous_toFun := continuous_quotient_mk'.comp (by fun_prop)
  source' := by
    change point (((2 * 0 : ℝ) : A), ((2 * 0 : ℝ) : B)) = point (0, 0); simp
  target' := by
    apply congrArg point; apply Prod.ext
    · change ((2 * 1 : ℝ) : A) = 0; apply (AddCircle.coe_eq_zero_iff _).mpr; exact ⟨2, by norm_num⟩
    · change ((2 * 1 : ℝ) : B) = 0; rw [mul_one, AddCircle.coe_period]

private abbrev delta : A := H (-4 / 3)
/-- **The sloping loop fixes each lower sheet of the skew torus cover.**

For the cover represented by $(3x+y,y)$, lift the Klein bottle loop $(2t,2t)$ from any point
$(a,0)$ above the origin. The lift returns to $(a,0)$, for each of the three choices of
horizontal third-root label.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The lower-level
transport formula is derived here. -/
public theorem skew_lower (a : F 0) :
    skew_covering.monodromy (.mk slopeLoop) (skewLabels (a, false)) = skewLabels (a, false) := by
  let l : C(I, T) := ⟨fun t ↦ (a.val, V (2 * t.val)), by fun_prop⟩
  have hl : skewMap ∘ l = slopeLoop := by
    funext t; apply congrArg point; apply Prod.ext
    · change 3 • a.val + red (V (2 * t.val)) = H (2 * t.val); rw [a.property, zero_add, red_real]
    · rfl
  have hz : l 0 = (skewLabels (a, false)).val := by
    change (a.val, V (2 * 0)) = (a.val, 0); simp [V]
  apply Subtype.ext
  refine (skew_covering.monodromy_eq_apply_one (γ := slopeLoop) (e := skewLabels (a, false))
    (Γ := l) hl hz).trans ?_
  change (a.val, V (2 * 1)) = (a.val, 0); rw [mul_one, show V 2 = 0 from AddCircle.coe_period _]

/-- **The same sloping loop cycles the upper sheets of the skew torus cover.**

Under the skew torus cover, lift the loop $(2t,2t)$ from an upper point $(a,1)$ over the origin.
Its endpoint is $(a-4/3,1)$, with horizontal coordinate modulo one. This is a nonzero third-turn
and permutes the three upper sheets cyclically.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. The nonclosing lift
and its displacement are derived here. -/
public theorem skew_upper (a : F 0) :
    let t := (((-4/3 : ℝ)) : A)
    (skew_covering.monodromy (.mk slopeLoop) (skewLabels (a, true))).val =
      (a.val + t, ((1 : ℝ) : B)) := by
  let l : C(I, T) := ⟨fun t ↦ (a.val + H (-4 * t.val / 3), V (2 * t.val) + sh), by fun_prop⟩
  have hl : skewMap ∘ l = slopeLoop := by
    funext t; apply (point_eq_iff ..).mpr; right; apply Prod.ext
    · change 3 • (a.val + H (-4 * t.val / 3)) + red (V (2 * t.val) + sh) = -H (2 * t.val)
      rw [nsmul_add, a.property, zero_add, map_add, redShift, add_zero, red_real,
        ← AddCircle.coe_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_neg]
      congr 1; simp [nsmul_eq_mul]; ring
    · rfl
  have hz : l 0 = (skewLabels (a, true)).val := by
    change (a.val + H (-4 * 0 / 3), V (2 * 0) + sh) = (a.val, sh); simp
  refine (skew_covering.monodromy_eq_apply_one (γ := slopeLoop) (e := skewLabels (a, true))
    (Γ := l) hl hz).trans ?_
  change (a.val + H (-4 * 1 / 3), V (2 * 1) + sh) = (a.val + delta, sh)
  rw [mul_one, mul_one, show V 2 = 0 from AddCircle.coe_period _, zero_add]

private lemma obstruction {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {x : X} (a b : p ⁻¹' {x}) (γ : Path x x)
    (ha : hp.monodromy (.mk γ) a = a) (hb : hp.monodromy (.mk γ) b ≠ b) :
    ¬ ∃ d : deck p, d • a.val = b.val := by
  rintro ⟨d, hd⟩
  have hh := hp.monodromy_deck_smul d (.mk γ) a
  have hdb : (⟨d • a.val, (deck.proj_smul d _).trans a.property⟩ : p ⁻¹' {x}) = b := Subtype.ext hd
  rw [hdb, ha, hd] at hh
  exact hb (Subtype.ext hh)
private abbrev zeroThird : F 0 := ⟨0, smul_zero _⟩
private abbrev third : F 0 := ⟨H (1 / 3), by
  rw [← AddCircle.coe_nsmul, show 3 • (1/3 : ℝ) = 1 by norm_num, AddCircle.coe_period]⟩
private lemma third_neg : -third.val ≠ third.val := by
  intro h
  have hc : H (-1/3) = H (1/3) := by simpa only [H, neg_div, AddCircle.coe_neg] using h
  have hz : H (-1/3 - 1/3) = 0 := by
    change ((↑((-1/3 : ℝ) - 1/3)) : A) = 0
    rw [AddCircle.coe_sub, show (↑(-1/3 : ℝ) : A) = ↑(1/3 : ℝ) from hc, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  have hr : (k : ℝ) * 3 = -2 := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  have : k * 3 = (-2 : ℤ) := by exact_mod_cast hr
  omega
private lemma d_ne : delta ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  have hr : (k : ℝ) * 3 = -4 := by rw [zsmul_eq_mul, mul_one] at hk; linarith
  have : k * 3 = (-4 : ℤ) := by exact_mod_cast hr
  omega

/-- **The three-sheeted Klein bottle self-cover is not normal.**

The full deck group of the horizontal tripling self-cover does not act transitively on the fiber
over the origin. The vertical glide loop has a closed lift at the zero label but not at the
third-turn label, which a deck transformation cannot change.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Proposition 1.39(a),
printed p. 71, relates normality to the covering subgroup. The explicit endpoint obstruction for
this self-cover is derived here. -/
public theorem self_not_normal : ¬ IsQuotientCoveringMap selfMap (deck selfMap) := by
  intro h
  have hh := h.apply_eq_iff_mem_orbit.mp (show selfMap (selfLabels 0 third).val =
      selfMap (selfLabels 0 zeroThird).val from (selfLabels 0 third).property.trans
        (selfLabels 0 zeroThird).property.symm)
  apply obstruction self_covering (selfLabels 0 zeroThird) (selfLabels 0 third) vertical ?_ ?_ hh
  · rw [self_motion]; apply congrArg (selfLabels 0); exact Subtype.ext (neg_zero : -(0 : A) = 0)
  · rw [self_motion]; intro eq; exact third_neg (congrArg Subtype.val ((selfLabels 0).injective eq))

/-- **The six-sheeted skew torus cover of the Klein bottle is not normal.**

The full deck group of the torus cover represented by $(3x+y,y)$ cannot carry the point $(0,0)$
to $(0,1)$ above the origin. The same sloping base loop lifts closed at the first point and not
at the second, so deck transitivity fails.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81, for the two nonnormal Klein bottle covers. Proposition 1.39(a),
printed p. 71, relates deck transitivity to subgroup normality. The two-height obstruction for
the skew cover is derived here. -/
public theorem skew_not_normal : ¬ IsQuotientCoveringMap skewMap (deck skewMap) := by
  intro h
  let a := skewLabels (zeroThird, false)
  let b := skewLabels (zeroThird, true)
  have hh := h.apply_eq_iff_mem_orbit.mp (show skewMap b.val = skewMap a.val from
    b.property.trans a.property.symm)
  apply obstruction skew_covering a b slopeLoop (skew_lower zeroThird) ?_ hh
  intro eq
  have eq₁ := congrArg (fun z : skewMap ⁻¹' {point 0} ↦ z.val.1) eq
  rw [show ((skew_covering.monodromy (.mk slopeLoop) b).val).1 = zeroThird.val + delta from
    congrArg Prod.fst (skew_upper zeroThird)] at eq₁
  exact d_ne (add_eq_left.mp eq₁)

private instance : LocallyPathConnectedSpace A :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientMap
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
private instance : LocallyPathConnectedSpace B :=
  ((AddCircle.isCoveringMap_coe (2 : ℝ)).isQuotientMap
    QuotientAddGroup.mk_surjective).locallyPathConnectedSpace

/-- **The marked image subgroup of the horizontal Klein bottle self-cover is not normal.**

At any mark of the horizontal tripling self-cover, the induced fundamental group has a
nonnormal image in the fundamental group of the base Klein bottle, not merely a proper image.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81. Proposition 1.39(a), p. 71, gives the equivalence of
normality of a connected covering and normality of its image subgroup. This application to
the degree-three self-cover is derived here. -/
public theorem self_range_not_normal {b : Bottle} (z : selfMap ⁻¹' {b}) :
    ¬ (mapOfEq ⟨selfMap, self_covering.continuous⟩ z.property).range.Normal := by
  have := baseCover.toIsQuotientMap.locallyPathConnectedSpace
  exact fun h ↦ self_not_normal (self_covering.isQuotientCoveringMap_deck_of_normal
    self_covering.surjective z h)

/-- **The marked image subgroup of the skew torus cover is not normal.**

At any mark of the six-sheeted torus cover represented by $(x,y)\mapsto(3x+y,y)$, the
fundamental-group image is a nonnormal subgroup of the Klein bottle fundamental group.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s online edition,
§1.3, Exercise 20, printed p. 81. The general normality criterion is Proposition 1.39(a),
p. 71; its application to this skew torus cover is derived here. -/
public theorem skew_range_not_normal {b : Bottle} (z : skewMap ⁻¹' {b}) :
    ¬ (mapOfEq ⟨skewMap, skew_covering.continuous⟩ z.property).range.Normal :=
  fun h ↦ skew_not_normal (skew_covering.isQuotientCoveringMap_deck_of_normal
    skew_covering.surjective z h)

end KleinCover
