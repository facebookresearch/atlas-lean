/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SuspensionHomomorphism
public import MathlibExt.Topology.Category.PointedTopCat
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# Pinch addition on maps out of a suspension

The equatorial pinch runs the first map on the lower half of the cylinder and the second
map on the upper half. Collapsing either summand of the wedge leaves a reparametrization
of the suspension homotopic to the identity through based maps. The wedge axiom then
gives additivity for both variances.

## References

* A. Hatcher, *Algebraic Topology*, author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Lemma 4.60
  and proof, pp. 400–401. Page numbers here are those of that edition.
-/

public noncomputable section
open Topology Set Function ContinuousMap CategoryTheory CategoryTheory.Limits
open scoped unitInterval
universe u v w
namespace Topology.SuspensionPinch
variable {X : Type u} [TopologicalSpace X] (x : X)

-- The existing reduced suspension with its distinguished point, packaged for based morphisms.
abbrev suspension : PointedTopCat.{u} := Under.mk (TopCat.ofHom
  (.const PUnit.{u + 1} (ReducedSuspension.point x)))

private abbrev pt (K : PointedTopCat.{u}) := K.hom PUnit.unit
private abbrev pr := ReducedSuspension.proj x
private def projectMap : C(I × X, ReducedSuspension x) :=
  ⟨pr x, (ReducedSuspension.isQuotientMap_proj x).continuous⟩
private theorem Q : IsQuotientMap (projectMap x) := ReducedSuspension.isQuotientMap_proj x

omit [TopologicalSpace X] in
private theorem rim {z : I × X} (h : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = x) :
    pr x z = ReducedSuspension.point x := (ReducedSuspension.proj_eq_point_iff ..).mpr h

private def clip (r : ℝ) : I := projIcc 0 1 zero_le_one r
private def lower (t : I) : I := clip (2 * t.val)
private def upper (t : I) : I := clip (2 * t.val - 1)
@[local fun_prop] private theorem lower_cont : Continuous lower := by unfold lower clip; fun_prop
@[local fun_prop] private theorem upper_cont : Continuous upper := by unfold upper clip; fun_prop
private theorem upper_zero (t : I) (ht : t.val ≤ 1 / 2) : upper t = 0 := by
  unfold upper clip; rw [projIcc_of_le_left (hx := show 2 * t.val - 1 ≤ 0 by linarith)]; rfl
private theorem lower_one (t : I) (ht : 1 / 2 ≤ t.val) : lower t = 1 := by
  unfold lower clip; rw [projIcc_of_right_le (hx := show 1 ≤ 2 * t.val by linarith)]; rfl
private theorem lower_zero : lower 0 = 0 := by unfold lower clip; norm_num [projIcc]
private theorem upper_one : upper 1 = 1 := by unfold upper clip; norm_num [projIcc]

variable {K : PointedTopCat.{u}}
private def halves (f g : suspension x ⟶ K) : C(I × X, K.right) where
  toFun z := if z.1.val ≤ 1 / 2 then f.right (pr x (lower z.1, z.2))
    else g.right (pr x (upper z.1, z.2))
  continuous_toFun := by
    have cl (a : C(I, I)) : Continuous (fun z : I × X ↦ pr x (a z.1, z.2)) :=
      (Q x).continuous.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
    apply Continuous.if_le (f.right.hom.continuous.comp (cl ⟨_, lower_cont⟩))
      (g.right.hom.continuous.comp (cl ⟨_, upper_cont⟩))
      (continuous_subtype_val.comp continuous_fst) continuous_const
    intro z hz; change z.1.val = 1 / 2 at hz
    change f.right (pr x (lower z.1, z.2)) = g.right (pr x (upper z.1, z.2))
    rw [lower_one z.1 hz.ge, upper_zero z.1 hz.le, rim x (Or.inr (Or.inl rfl)), rim x (Or.inl rfl)]
    exact (PointedTopCat.map_basepoint f).trans (PointedTopCat.map_basepoint g).symm

private theorem halves_rim (f g : suspension x ⟶ K) (z : I × X)
    (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = x) : halves x f g z = pt K := by
  rcases z with ⟨t, y⟩; rcases hz with h | h | h
  · change t = 0 at h; subst t; change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num), lower_zero, rim x (Or.inl rfl)]
    exact PointedTopCat.map_basepoint f
  · change t = 1 at h; subst t; change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right (by norm_num), upper_one, rim x (Or.inr (Or.inl rfl))]
    exact PointedTopCat.map_basepoint g
  · change y = x at h; subst y; change (if _ then _ else _) = _
    split_ifs <;> rw [rim x (Or.inr (Or.inr rfl))] <;> exact PointedTopCat.map_basepoint _

private theorem factors (f g : suspension x ⟶ K) :
    FactorsThrough (halves x f g) (projectMap x) := by
  intro a b e; rcases (ReducedSuspension.proj_eq_iff x ..).mp e with rfl | ⟨ha, hb⟩
  · rfl
  · exact (halves_rim x f g _ ha).trans (halves_rim x f g _ hb).symm
private def down (f g : suspension x ⟶ K) : C(ReducedSuspension x, K.right) :=
  (Q x).lift (halves x f g) (factors x f g)
private theorem down_proj (f g : suspension x ⟶ K) (z : I × X) :
    down x f g (pr x z) = halves x f g z :=
  ContinuousMap.congr_fun ((Q x).lift_comp (halves x f g) (factors x f g)) z

/-- **Pinch addition of two maps out of a reduced suspension.** Given two based maps
from the same reduced suspension to a pointed space, run the first map on the first half
of the suspension coordinate and the second on the second half, at twice the speed.
The equator maps to the basepoint. The result is a continuous based map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4.60 and proof, pp. 400–401, for based CW complexes. The
representative formula here applies to arbitrary pointed spaces. -/
def sum (f g : suspension x ⟶ K) : suspension x ⟶ K := Under.homMk (TopCat.ofHom (down x f g)) (by
  apply TopCat.ext; rintro ⟨⟩; change down x f g (ReducedSuspension.point x) = pt K
  have e := rim x (z := ((0 : I), x)) (.inl rfl)
  rw [← e, down_proj]; exact halves_rim x f g _ (.inl rfl))

theorem sum_lower (f g : suspension x ⟶ K) (t : I) (y : X) (ht : t.val ≤ 1 / 2) :
    (sum x f g).right (ReducedSuspension.proj x (t, y)) =
      f.right (ReducedSuspension.proj x (⟨2 * t.val, by linarith [t.2.1], by linarith⟩, y)) := by
  change down x f g _ = _; rw [down_proj]; change (if _ then _ else _) = _
  rw [ite_eq_left ht]; have h : 2 * t.val ∈ I := ⟨by linarith [t.2.1], by linarith⟩
  rw [lower, clip, projIcc_of_mem (hx := h)]

theorem sum_upper (f g : suspension x ⟶ K) (t : I) (y : X) (ht : 1 / 2 < t.val) :
    (sum x f g).right (ReducedSuspension.proj x (t, y)) =
      g.right (ReducedSuspension.proj x
        (⟨2 * t.val - 1, by linarith, by linarith [t.2.2]⟩, y)) := by
  change down x f g _ = _; rw [down_proj]; change (if _ then _ else _) = _
  rw [ite_eq_right (not_le.mpr ht)]
  have h : 2 * t.val - 1 ∈ I := ⟨by linarith, by linarith [t.2.2]⟩
  rw [upper, clip, projIcc_of_mem (hx := h)]

/-- **Pinch addition commutes with based postcomposition.** Postcomposing the sum of two
based suspension maps with a third based map gives the sum of their composites, already
as continuous maps before passing to homotopy classes.

Source: This representative identity is derived here for the pinch in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, proof of Lemma 4.60, pp. 400–401. -/
theorem sum_comp (f g : suspension x ⟶ K) {L : PointedTopCat.{u}} (k : K ⟶ L) :
    sum x f g ≫ k = sum x (f ≫ k) (g ≫ k) := by
  apply Under.UnderMorphism.ext; apply TopCat.ext; intro z
  obtain ⟨⟨t, y⟩, rfl⟩ := (Q x).surjective z
  change k.right (down x f g (pr x (t, y))) = down x _ _ (pr x (t, y)); rw [down_proj, down_proj]
  change k.right (if _ then _ else _) = (if _ then _ else _); split_ifs <;> rfl

private abbrev S := suspension x
private abbrev W := S x ⨿ S x
-- The based constant map is sent to zero by the binary wedge comparison.
private def constant (A B : PointedTopCat.{u}) : A ⟶ B :=
  Under.homMk (TopCat.const (pt B)) (by ext; rfl)

/-- **Equatorial pinch into the wedge of two suspensions.** The lower and upper halves
map to the first and second copies of the reduced suspension in their pointed coproduct.
The equator is sent to the common basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Lemma 4.60, pp. 400–401. Here the same construction is
made without CW hypotheses. -/
def pinch : suspension x ⟶ suspension x ⨿ suspension x := sum x coprod.inl coprod.inr

/-- **Adding based maps is pinching and then applying the maps on the two summands.**
For maps $f,g$ from the reduced suspension to one pointed space, their pinch sum factors
through the pointed coproduct via the map that restricts to $f$ and $g$ on its summands.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Lemma 4.60, pp. 400–401, for based CW complexes. Here
the factorization holds for actual maps of arbitrary pointed spaces. -/
@[simp] theorem pinch_desc (f g : suspension x ⟶ K) : pinch x ≫ coprod.desc f g = sum x f g := by
  rw [pinch, sum_comp, coprod.inl_desc, coprod.inr_desc]

private def leftProj : W x ⟶ S x := coprod.desc (𝟙 _) (constant _ _)
private def rightProj : W x ⟶ S x := coprod.desc (constant _ _) (𝟙 _)

private def timeEval (a : C(I, I)) : C(I × (I × X), ReducedSuspension x) :=
  ⟨fun z ↦ pr x (Icc.convexComb (a z.2.1) z.2.1 z.1, z.2.2), (Q x).continuous.comp (by fun_prop)⟩
private def timeQuot : C(I × (I × X), I × ReducedSuspension x) :=
  (ContinuousMap.id I).prodMap (projectMap x)
private theorem qt : IsQuotientMap (timeQuot x) := (Q x).prodMap_right
private theorem time_factors (a : C(I, I)) (ha₀ : a 0 = 0) (ha₁ : a 1 = 1) :
    FactorsThrough (timeEval x a) (timeQuot x) := by
  rintro ⟨s, t, y⟩ ⟨s', t', y'⟩ e
  change (s, pr x (t, y)) = (s', pr x (t', y')) at e
  rcases Prod.mk.inj e with ⟨rfl, he⟩
  rcases (ReducedSuspension.proj_eq_iff x ..).mp he with eq | ⟨hl, hr⟩
  · rcases Prod.mk.inj eq with ⟨rfl, rfl⟩; rfl
  · have atRim {t : I} {y : X} (hv : t = 0 ∨ t = 1 ∨ y = x) :
        timeEval x a (s, t, y) = ReducedSuspension.point x := by
      change pr x (Icc.convexComb (a t) t s, y) = _; apply rim
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (by rw [ha₀, Icc.convexComb_eq])
      · exact Or.inr (Or.inl (by rw [ha₁, Icc.convexComb_eq]))
      · exact Or.inr (Or.inr rfl)
    exact (atRim hl).trans (atRim hr).symm

private def changeTime (a : C(I, I)) (ha₀ : a 0 = 0) (ha₁ : a 1 = 1) :
    C(I × ReducedSuspension x, ReducedSuspension x) :=
  (qt x).lift (timeEval x a) (time_factors x a ha₀ ha₁)
private theorem changeTime_proj (a : C(I, I)) (ha₀ : a 0 = 0) (ha₁ : a 1 = 1) (s t : I) (y : X) :
    changeTime x a ha₀ ha₁ (s, pr x (t, y)) = pr x (Icc.convexComb (a t) t s, y) := by
  exact ContinuousMap.congr_fun
    ((qt x).lift_comp (timeEval x a) (time_factors x a ha₀ ha₁)) (s, t, y)

private theorem warp_homotopic (f : S x ⟶ S x) (a : C(I, I)) (ha₀ : a 0 = 0) (ha₁ : a 1 = 1)
    (h : ∀ t y, f.right (pr x (t, y)) = pr x (a t, y)) :
    f.right.hom.HomotopicRel (.id _) {ReducedSuspension.point x} := by
  refine ⟨⟨⟨changeTime x a ha₀ ha₁, ?_, ?_⟩, ?_⟩⟩
  · intro z; obtain ⟨⟨t, y⟩, rfl⟩ := (Q x).surjective z
    change changeTime x a ha₀ ha₁ (0, pr x (t, y)) = f.right (pr x (t, y))
    rw [changeTime_proj, Icc.convexComb_zero, h]
  · intro z; obtain ⟨⟨t, y⟩, rfl⟩ := (Q x).surjective z
    change changeTime x a ha₀ ha₁ (1, pr x (t, y)) = pr x (t, y)
    rw [changeTime_proj, Icc.convexComb_one]
  · rintro s z rfl; have eq := rim x (z := ((0 : I), x)) (.inl rfl)
    change changeTime x a ha₀ ha₁ (s, ReducedSuspension.point x) =
      f.right (ReducedSuspension.point x)
    rw [← eq, changeTime_proj, h, ha₀, Icc.convexComb_eq]

private theorem counit_left :
    (pinch x ≫ leftProj x).right.hom.HomotopicRel (.id _) {ReducedSuspension.point x} := by
  apply warp_homotopic x _ (⟨lower, lower_cont⟩ : C(I, I)) lower_zero (lower_one 1 (by norm_num))
  intro t y; rw [leftProj, pinch_desc]; change down x _ _ _ = _; rw [down_proj]
  change (if t.val ≤ 1 / 2 then _ else _) = _; split_ifs with h
  · rfl
  · change ReducedSuspension.point x = pr x (lower t, y)
    rw [lower_one _ (le_of_not_ge h), rim x (Or.inr (Or.inl rfl))]
private theorem counit_right :
    (pinch x ≫ rightProj x).right.hom.HomotopicRel (.id _) {ReducedSuspension.point x} := by
  apply warp_homotopic x _ (⟨upper, upper_cont⟩ : C(I, I)) (upper_zero 0 (by norm_num)) upper_one
  intro t y; rw [rightProj, pinch_desc]; change down x _ _ _ = _; rw [down_proj]
  change (if t.val ≤ 1 / 2 then _ else _) = _; split_ifs with h
  · change ReducedSuspension.point x = pr x (upper t, y)
    rw [upper_zero _ h, rim x (Or.inl rfl)]
  · rfl

/-- **Collapsing either summand after pinching is based homotopic to the identity.**
Take the retraction from the binary wedge of the reduced suspension to its first or second
summand, sending the other summand to the basepoint. Its composite with the pinch map
is homotopic to the identity by a homotopy fixing the suspension basepoint throughout.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Lemma 4.60, pp. 400–401, for based CW complexes. The
pointed homotopies here apply to arbitrary pointed spaces. -/
theorem pinch_collapse (i : Bool) (r : suspension x ⨿ suspension x ⟶ suspension x)
    (hid : (if i then coprod.inr else coprod.inl) ≫ r = 𝟙 (suspension x))
    (hbase : ∀ z : ReducedSuspension x,
      ((if i then coprod.inl else coprod.inr) ≫ r).right z = ReducedSuspension.point x) :
    (pinch x ≫ r).right.hom.HomotopicRel (.id _) {ReducedSuspension.point x} := by
  cases i
  · have e : r = leftProj x := by
      apply coprod.hom_ext
      · rw [leftProj, coprod.inl_desc]; exact hid
      · rw [leftProj, coprod.inr_desc]; apply Under.UnderMorphism.ext; apply TopCat.ext; exact hbase
    exact e ▸ counit_left x
  · have e : r = rightProj x := by
      apply coprod.hom_ext
      · rw [rightProj, coprod.inl_desc]
        apply Under.UnderMorphism.ext; apply TopCat.ext; exact hbase
      · rw [rightProj, coprod.inr_desc]; exact hid
    exact e ▸ counit_right x

-- The algebraic step uses only a binary wedge. It needs no infinite sums in the target category.
private theorem add_cov {D : Type*} [Category* D] [Preadditive D] {A W K : D}
    (i j : A ⟶ W) (q r : W ⟶ A) (c : A ⟶ W) (m : W ⟶ K)
    (hw : IsColimit (BinaryCofan.mk i j)) (iq : i ≫ q = 𝟙 _) (ir : i ≫ r = 0)
    (jq : j ≫ q = 0) (jr : j ≫ r = 𝟙 _) (cq : c ≫ q = 𝟙 _) (cr : c ≫ r = 𝟙 _) :
    c ≫ m = i ≫ m + j ≫ m := by
  have total : q ≫ i + r ≫ j = 𝟙 W := by
    apply BinaryCofan.IsColimit.hom_ext hw
    · change i ≫ _ = i ≫ 𝟙 W; simp [Preadditive.comp_add, ← Category.assoc, iq, ir]
    · change j ≫ _ = j ≫ 𝟙 W; simp [Preadditive.comp_add, ← Category.assoc, jq, jr]
  calc c ≫ m = (c ≫ (q ≫ i + r ≫ j)) ≫ m := by rw [total, Category.comp_id]
       _ = _ := by simp [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, cq, cr]

private theorem add_contra {D : Type*} [Category* D] [Preadditive D] {A W K : D}
    (i j : W ⟶ A) (q r : A ⟶ W) (c : W ⟶ A) (m : K ⟶ W)
    (hw : IsLimit (BinaryFan.mk i j)) (iq : q ≫ i = 𝟙 _) (ir : r ≫ i = 0)
    (jq : q ≫ j = 0) (jr : r ≫ j = 𝟙 _) (cq : q ≫ c = 𝟙 _) (cr : r ≫ c = 𝟙 _) :
    m ≫ c = m ≫ i + m ≫ j := by
  have total : i ≫ q + j ≫ r = 𝟙 W := by
    apply BinaryFan.IsLimit.hom_ext hw
    · change _ ≫ i = 𝟙 W ≫ i; simp [Preadditive.add_comp, Category.assoc, iq, ir]
    · change _ ≫ j = 𝟙 W ≫ j; simp [Preadditive.add_comp, Category.assoc, jq, jr]
  calc m ≫ c = m ≫ (i ≫ q + j ≫ r) ≫ c := by rw [total, Category.id_comp]
       _ = _ := by simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, cq, cr]

private theorem constant_inclusions : constant (S x) (S x) ≫ (coprod.inl : S x ⟶ W x) =
    constant (S x) (S x) ≫ coprod.inr := by
  apply Under.UnderMorphism.ext; apply TopCat.ext; intro z
  exact (PointedTopCat.map_basepoint (coprod.inl : S x ⟶ W x)).trans
    (PointedTopCat.map_basepoint (coprod.inr : S x ⟶ W x)).symm

section Functor
variable (P : ObjectProperty PointedTopCat.{u}) (hs : P (suspension x))
  (hw : P (suspension x ⨿ suspension x))
local notation "inside(" f ", " a ", " b ")" =>
  ObjectProperty.homMk (X := (⟨_, a⟩ : P.FullSubcategory)) (Y := ⟨_, b⟩) f
variable {D : Type w} [Category.{v} D] [Preadditive D] {K : PointedTopCat.{u}} (hk : P K)

private theorem pair_eq : inside(constant (S x) (S x), hs, hs) ≫ inside(coprod.inl, hs, hw) =
    inside(constant (S x) (S x), hs, hs) ≫ inside(coprod.inr, hs, hw) :=
  ObjectProperty.hom_ext _ (constant_inclusions x)

private theorem cov_zero (F : P.FullSubcategory ⥤ D)
    (hW : IsColimit (BinaryCofan.mk (F.map inside(coprod.inl, hs, hw))
      (F.map inside(coprod.inr, hs, hw)))) : F.map inside(constant (S x) (S x), hs, hs) = 0 := by
  have h := congrArg F.map (pair_eq x P hs hw)
  rw [F.map_comp, F.map_comp] at h
  let d := BinaryCofan.IsColimit.desc hW (𝟙 _) 0
  have dl : F.map inside(coprod.inl, hs, hw) ≫ d = 𝟙 _ := BinaryCofan.IsColimit.inl_desc hW _ _
  have dr : F.map inside(coprod.inr, hs, hw) ≫ d = 0 := BinaryCofan.IsColimit.inr_desc hW _ _
  have e := congrArg (fun k ↦ k ≫ d) h
  simpa only [Category.assoc, dl, dr, Category.comp_id, comp_zero] using e

private theorem contra_zero (F : P.FullSubcategoryᵒᵖ ⥤ D)
    (hW : IsLimit (BinaryFan.mk (F.map inside(coprod.inl, hs, hw).op)
      (F.map inside(coprod.inr, hs, hw).op))) :
    F.map inside(constant (S x) (S x), hs, hs).op = 0 := by
  have h := congrArg (fun k ↦ F.map (Quiver.Hom.op k)) (pair_eq x P hs hw)
  simp only [op_comp, F.map_comp] at h
  let d := BinaryFan.IsLimit.lift hW (𝟙 _) 0
  have dl : d ≫ F.map inside(coprod.inl, hs, hw).op = 𝟙 _ := BinaryFan.IsLimit.lift_fst hW _ _
  have dr : d ≫ F.map inside(coprod.inr, hs, hw).op = 0 := BinaryFan.IsLimit.lift_snd hW _ _
  have e := congrArg (fun k ↦ d ≫ k) h
  simpa only [← Category.assoc, dl, dr, Category.id_comp, zero_comp] using e

/-- **Covariant homotopy and wedge axioms make suspension addition additive.** Let a
covariant functor on a full subcategory of based spaces have values in a preadditive
category, for example abelian groups. Suppose the images of the two wedge inclusions
exhibit their target as a coproduct, and the functor sends based
homotopic endomorphisms of the suspension to equal maps. For any two based maps from
that suspension to an object of the subcategory, the functor sends their pinch sum to
the sum of the induced maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4.60, pp. 400–401, for functors on based CW complexes
with values in abelian groups. The local wedge hypotheses and preadditive target are used here. -/
theorem map_sum (F : P.FullSubcategory ⥤ D)
    (hW : IsColimit (BinaryCofan.mk (F.map inside(coprod.inl, hs, hw))
      (F.map inside(coprod.inr, hs, hw))))
    (hH : ∀ f g : suspension x ⟶ suspension x, f.right.hom.HomotopicRel g.right.hom
      {ReducedSuspension.point x} → F.map inside(f, hs, hs) = F.map inside(g, hs, hs))
    (f g : suspension x ⟶ K) :
    F.map inside(sum x f g, hs, hk) = F.map inside(f, hs, hk) + F.map inside(g, hs, hk) := by
  have zero : F.map inside(constant (S x) (S x), hs, hs) = 0 := cov_zero x P hs hw F hW
  have comp {A B Z : PointedTopCat.{u}} (ha : P A) (hb : P B) (hz : P Z) (i : A ⟶ B) (j : B ⟶ Z) :
      F.map inside(i, ha, hb) ≫ F.map inside(j, hb, hz) = F.map inside(i ≫ j, ha, hz) :=
    (F.map_comp _ _).symm
  have ident : F.map inside(𝟙 (S x), hs, hs) = 𝟙 _ := F.map_id _
  have h := add_cov (F.map inside(coprod.inl, hs, hw)) (F.map inside(coprod.inr, hs, hw))
    (F.map inside(leftProj x, hw, hs)) (F.map inside(rightProj x, hw, hs))
    (F.map inside(pinch x, hs, hw)) (F.map inside(coprod.desc f g, hw, hk)) hW
    (by rw [comp, leftProj, coprod.inl_desc, ident])
    (by rw [comp, rightProj, coprod.inl_desc, zero])
    (by rw [comp, leftProj, coprod.inr_desc, zero])
    (by rw [comp, rightProj, coprod.inr_desc, ident])
    (by rw [comp, hH _ (𝟙 _) (counit_left x), ident])
    (by rw [comp, hH _ (𝟙 _) (counit_right x), ident])
  simpa only [comp, pinch_desc, coprod.inl_desc, coprod.inr_desc] using h

/-- **Contravariant homotopy and wedge axioms make suspension addition additive.** Let
a contravariant functor on a full subcategory of based spaces take values in a preadditive
category. Suppose restriction to the two summands exhibits the image of their wedge as a
product, and based homotopic suspension endomorphisms induce equal maps.
For two maps from the suspension to a common target, pullback by their pinch sum is the
sum of the two pullbacks.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Lemma 4.60, pp. 400–401, for abelian-group-valued functors on
based CW complexes. The local product hypotheses and preadditive target are used here. -/
theorem comap_sum (F : P.FullSubcategoryᵒᵖ ⥤ D)
    (hW : IsLimit (BinaryFan.mk (F.map inside(coprod.inl, hs, hw).op)
      (F.map inside(coprod.inr, hs, hw).op)))
    (hH : ∀ f g : suspension x ⟶ suspension x, f.right.hom.HomotopicRel g.right.hom
      {ReducedSuspension.point x} → F.map inside(f, hs, hs).op = F.map inside(g, hs, hs).op)
    (f g : suspension x ⟶ K) :
    F.map inside(sum x f g, hs, hk).op =
      F.map inside(f, hs, hk).op + F.map inside(g, hs, hk).op := by
  have comp {A B Z : PointedTopCat.{u}} (ha : P A) (hb : P B) (hz : P Z) (i : A ⟶ B) (j : B ⟶ Z) :
      F.map inside(j, hb, hz).op ≫ F.map inside(i, ha, hb).op = F.map inside(i ≫ j, ha, hz).op :=
    (F.map_comp _ _).symm
  have zero : F.map inside(constant (S x) (S x), hs, hs).op = 0 := contra_zero x P hs hw F hW
  have ident : F.map inside(𝟙 (S x), hs, hs).op = 𝟙 _ := F.map_id _
  have h := add_contra (F.map inside(coprod.inl, hs, hw).op) (F.map inside(coprod.inr, hs, hw).op)
    (F.map inside(leftProj x, hw, hs).op) (F.map inside(rightProj x, hw, hs).op)
    (F.map inside(pinch x, hs, hw).op) (F.map inside(coprod.desc f g, hw, hk).op) hW
    (by rw [comp, leftProj, coprod.inl_desc, ident])
    (by rw [comp, rightProj, coprod.inl_desc, zero])
    (by rw [comp, leftProj, coprod.inr_desc, zero])
    (by rw [comp, rightProj, coprod.inr_desc, ident])
    (by rw [comp, hH _ (𝟙 _) (counit_left x), ident])
    (by rw [comp, hH _ (𝟙 _) (counit_right x), ident])
  simpa only [comp, pinch_desc, coprod.inl_desc, coprod.inr_desc] using h

end Functor
end Topology.SuspensionPinch
