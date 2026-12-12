/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Attachment
public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreCup.Factors
import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleBlockClassification
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.BlockShuffleFaces
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Attaching spaces and the mixed four-cell coefficient

Use the actual pushouts of simplicial sets for both attachments. Read the sphere-pair
coefficient on the signed shuffle of its characteristic triangles using front and back
faces. For the wedge attachment both sphere restrictions of the new four-cell are constant.
-/

public noncomputable section

open CategoryTheory Limits SimplexCategory Opposite
open AlgebraicTopology.EilenbergZilber AlgebraicTopology.AlexanderWhitney
open scoped Simplicial BigOperators MonoidalCategory

namespace MooreCup.Attachment

private abbrev eval₂ := (evaluation _ (Type 0)).obj (op ⦋2⦌)
private abbrev sq := (IsPushout.of_hasPushout (SSet.boundary 2).ι (collapse _)).map eval₂
private def countTop : (Δ[2] _⦋2⦌) ⟶ ℤ :=
  ↾fun x => if SSet.stdSimplex.objEquiv x = 𝟙 _ then 1 else 0
private def countPoint : point.obj (op ⦋2⦌) ⟶ ℤ := ↾fun _ => 0

private lemma compatible : eval₂.map (SSet.boundary 2).ι ≫ countTop =
    eval₂.map (collapse (∂Δ[2] : SSet)) ≫ countPoint := by
  ext x; change (if SSet.stdSimplex.objEquiv x.val = 𝟙 _ then 1 else 0) = (0 : ℤ)
  rw [ite_eq_right]; intro e; have h := x.property
  change ¬Function.Surjective (SSet.stdSimplex.objEquiv x.val).toOrderHom at h
  rw [e] at h; exact h Function.surjective_id

def area : (sphere 2) _⦋2⦌ → ℤ := sq.desc countTop countPoint compatible

lemma area_triangle (f : ⦋2⦌ ⟶ ⦋2⦌) : area (triangle f) = if f = 𝟙 _ then 1 else 0 :=
  ConcreteCategory.congr_hom (sq.inl_desc countTop countPoint compatible)
    (SSet.stdSimplex.objEquiv.symm f)

lemma area_base : area (vertex ⦋2⦌) = 0 :=
  ConcreteCategory.congr_hom (sq.inr_desc countTop countPoint compatible) PUnit.unit

abbrev pair : SSet.{0} := sphere 2 ⊗ sphere 2

private abbrev F := frontInclusion 2 2 4 rfl
private abbrev B := backInclusion 2 2 4 rfl

def mixed (x : pair _⦋4⦌) : ℤ :=
  area ((sphere 2).map F.op x.1) * area ((sphere 2).map B.op x.2)

private lemma restrictTriangle {m n} (g : n ⟶ m) (f : m ⟶ ⦋2⦌) :
    (sphere 2).map g.op (triangle f) = triangle (g ≫ f) :=
  (ConcreteCategory.congr_hom ((disk 2).naturality g.op) (SSet.stdSimplex.objEquiv.symm f)).symm

private lemma vertex_map {a b : SimplexCategory} (g : a ⟶ b) :
    (sphere 2).map g.op (vertex b) = vertex a :=
  (ConcreteCategory.congr_hom ((base 2).naturality g.op) PUnit.unit).symm

/-- **The triangle area is an integral simplicial cocycle on the two-sphere.** On the
simplicial quotient of the triangle by its boundary, give the top triangle value one and
the basepoint value zero. The alternating sum of the four face evaluations on every
three-simplex is zero, including all degeneracies.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the sphere generators.
This normalized simplicial representative is derived here. -/
theorem area_cocycle (x : (sphere 2) _⦋3⦌) :
    (∑ i : Fin 4, (-1 : ℤ)^i.val * area ((sphere 2).δ i x)) = 0 := by
  let ev := (evaluation _ (Type 0)).obj (op ⦋3⦌)
  let P := (IsPushout.of_hasPushout (SSet.boundary 2).ι (collapse _)).map ev
  obtain ⟨y,hy⟩ | ⟨z,hz⟩ := Types.eq_or_eq_of_isPushout P x
  · let f : ⦋3⦌ ⟶ ⦋2⦌ := SSet.stdSimplex.objEquiv y
    have he : triangle f = x := hy
    rw [← he]; change (∑ i : Fin 4, _ * area ((sphere 2).map (δ i).op (triangle f))) = 0
    simp only [restrictTriangle, area_triangle]
    by_cases hf : Function.Surjective f.toOrderHom
    · have : Epi f := epi_iff_surjective.mpr hf
      obtain ⟨j,hj⟩ := eq_σ_of_epi f; rw [hj]; fin_cases j <;> decide +kernel
    · have hn (i : Fin 4) : δ i ≫ f ≠ 𝟙 _ := by
        intro e; apply hf; apply Function.Surjective.of_comp (g := (δ i).toOrderHom)
        exact (show Function.Surjective (δ i ≫ f).toOrderHom from e ▸ Function.surjective_id)
      simp [hn]
  · obtain ⟨⟩ := z; have he : vertex ⦋3⦌ = x := hz
    rw [← he]; change (∑ i : Fin 4, _ * area ((sphere 2).map (δ i).op (vertex _))) = 0
    simp [vertex_map, area_base]

/-- **The mixed cup evaluates to one on the product of two triangle spheres.** In the
product of two copies of the simplicial two-sphere $\Delta[2]/\partial\Delta[2]$, take
the six signed Eilenberg–Zilber shuffles of their characteristic triangles. Reading the first
sphere on the front two-face and the second on the back two-face gives total coefficient
one. Only the block shuffle contributes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the mixed cup on the
sphere product. The signed simplicial evaluation is derived here. -/
theorem mixed_shuffle : (∑ s : Shuffle 2 2, shuffleSignZ s *
    mixed (triangle s.leftHom, triangle s.rightHom)) = 1 := by
  classical
  rw [Finset.sum_eq_single (Shuffle.blockShuffle 2 2)]
  · have hf : F ≫ (Shuffle.blockShuffle 2 2).leftHom = 𝟙 _ :=
      Shuffle.frontInclusion_comp_blockShuffle_leftHom 2 2
    have hb : B ≫ (Shuffle.blockShuffle 2 2).rightHom = 𝟙 _ :=
      Shuffle.backInclusion_comp_blockShuffle_rightHom 2 2
    simp [mixed, restrictTriangle, hf, hb, area_triangle, Shuffle.shuffleSignZ_blockShuffle]
  · intro s _ h
    have hn : F ≫ s.leftHom ≠ 𝟙 _ := by
      intro he; have : Mono (F ≫ s.leftHom) := he ▸ inferInstanceAs (Mono (𝟙 ⦋2⦌))
      exact h (Shuffle.eq_blockShuffle_of_left_mono ..)
    simp [mixed, restrictTriangle, area_triangle, hn]
  · simp

abbrev wedge := pushout (base 2) (base 2)
abbrev wedgePoint : point ⟶ wedge := base 2 ≫ pushout.inl _ _
abbrev bouquet := pushout wedgePoint (base 4)
abbrev fourCell : sphere 4 ⟶ bouquet := pushout.inr _ _

@[expose] def intoPair : sphere 2 ⟶ pair :=
  CartesianMonoidalCategory.lift (collapse _ ≫ base 2) (𝟙 _)

private abbrev leftAxis : sphere 2 ⟶ pair :=
  CartesianMonoidalCategory.lift (𝟙 _) (collapse _ ≫ base 2)

private lemma map_point {Z : SSet.{0}} (f g : Z ⟶ point) : f = g := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  exact @Subsingleton.elim PUnit _ _ _

private def atPoint (Z : SSet.{0}) : Z ⟶ pair := collapse Z ≫ base 2 ≫ intoPair

private def onWedge : wedge ⟶ pair := pushout.desc leftAxis intoPair (by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftAxis, intoPair, ← Category.assoc,
    map_point (base 2 ≫ collapse _) (𝟙 _)])

def toPair : bouquet ⟶ pair := pushout.desc onWedge (atPoint _) (by
  rw [wedgePoint, Category.assoc, onWedge, pushout.inl_desc, atPoint]
  rw [← Category.assoc (base 4), map_point (base 4 ≫ collapse _) (𝟙 _), Category.id_comp]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl)

/-- **The four-sphere wedged onto the two spheres contributes zero mixed cup.** The map
from the wedge of two two-spheres and a four-sphere to the product of the two two-spheres
includes the axes and collapses the four-sphere. The front/back mixed cup vanishes on every
four-simplex coming from that four-sphere, in contrast to the sphere-pair product cell.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the trivially attached
four-cell. The simplicial model and its evaluation are derived here. -/
theorem mixed_wedge (x : (sphere 4) _⦋4⦌) : mixed ((fourCell ≫ toPair).app _ x) = 0 := by
  rw [show fourCell ≫ toPair = atPoint _ from pushout.inr_desc ..]
  change area ((sphere 2).map F.op (vertex _)) * _ = 0
  have he : (sphere 2).map F.op (vertex _) = vertex _ :=
    (ConcreteCategory.congr_hom ((base 2).naturality F.op) PUnit.unit).symm
  rw [he, area_base, zero_mul]

abbrev X₁ := pushout (fold ≫ intoPair) (SSet.boundary 3).ι
abbrev X₂ := pushout (fold ≫ (pushout.inr (base 2) (base 2)) ≫ pushout.inl wedgePoint (base 4))
  (SSet.boundary 3).ι

abbrev secondSphere : sphere 2 ⟶ bouquet :=
  pushout.inr (base 2) (base 2) ≫ pushout.inl wedgePoint (base 4)

lemma secondSphere_toPair : secondSphere ≫ toPair = intoPair := by
  simp [secondSphere, toPair, onWedge]

/-- **Collapsing the wedge four-cell extends across the common Moore attachment.** The
map from the bouquet to the sphere pair that collapses the four-sphere extends to a map
between the two simplicial sets obtained by gluing the tetrahedron to the second sphere
through its degree-two attaching map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed p. 307, for the two attachments. The
comparison map between the diagrams is derived here. -/
def collapseFour : X₂ ⟶ X₁ := pushout.desc (toPair ≫ pushout.inl _ _) (pushout.inr _ _) (by
  change (fold ≫ secondSphere) ≫ toPair ≫ pushout.inl _ _ = _
  rw [Category.assoc, ← Category.assoc secondSphere, secondSphere_toPair, ← Category.assoc,
    pushout.condition])

lemma collapseFour_tetrahedron : pushout.inr (fold ≫ secondSphere) (SSet.boundary 3).ι ≫
    collapseFour = pushout.inr _ _ := pushout.inr_desc ..

-- The map from the common Moore attachment in both diagrams.
def includeMoore {Z : SSet.{0}} (i : sphere 2 ⟶ Z) :
    moore ⟶ pushout (fold ≫ i) (SSet.boundary 3).ι :=
  pushout.desc (i ≫ pushout.inl _ _) (pushout.inr _ _) (by rw [← Category.assoc, pushout.condition])

lemma includeMoore_triangle {Z : SSet.{0}} (i : sphere 2 ⟶ Z) :
    pushout.inl fold (SSet.boundary 3).ι ≫ includeMoore i = i ≫ pushout.inl _ _ :=
  pushout.inl_desc ..

lemma includeMoore_tetrahedron {Z : SSet.{0}} (i : sphere 2 ⟶ Z) :
    pushout.inr fold (SSet.boundary 3).ι ≫ includeMoore i = pushout.inr _ _ :=
  pushout.inr_desc ..

/-- **Mixed cell coefficients from the two attaching diagrams distinguish the product rings.**
Read the mixed coefficient of the sphere pair by the signed shuffle of its triangles, and
that of the bouquet on its characteristic four-simplex. In the integral cellular algebras
with these coefficients, no injective ring map from the first product cohomology to the
second preserves degrees two and five. The degree-two incidences in both models are the
alternating boundary readings of the common folded tetrahedron.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308. The simplicial incidence
witnesses and the injectivity obstruction are derived here. -/
theorem incidence_counterexample :
    (∑ i : Fin 4, (-1 : ℤ)^i.val * area (SSet.yonedaEquiv (SSet.boundary.ι i ≫ fold))) = 2 ∧
    let k := ∑ s : Shuffle 2 2, shuffleSignZ s * mixed (triangle s.leftHom, triangle s.rightHom)
    let l := mixed ((fourCell ≫ toPair).app (op ⦋4⦌) (SSet.yonedaEquiv (disk 4)))
    ¬∃ F : H k →+* H l, Function.Injective F ∧
      (∀ x, Pure k 2 x → Pure l 2 (F x)) ∧ (∀ y, Pure k 5 y → Pure l 5 (F y)) := by
  constructor
  · rw [fold_incidence area area_base, area_triangle]; simp
  · dsimp only; rw [mixed_shuffle, mixed_wedge]; rintro ⟨F,hi,h₂,h₅⟩
    exact no_graded_injection F hi h₂ h₅

end MooreCup.Attachment
