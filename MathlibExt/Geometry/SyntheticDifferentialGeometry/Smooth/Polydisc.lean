/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Polydisc.OpenSite
public import MathlibExt.Geometry.Manifold.OpenSubset
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Smooth real polydisc bodies

The regular point maps are literally `ContMDiff ∞` between the inherited manifolds on real
polydisc opens. Identity, composition, constants, coordinate products, local regularity, and
regular inverse composition are proved using the manifold APIs. The associated body site has
no infinitesimally thickened objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ContDiff

namespace SyntheticDifferentialGeometry.Smooth

open Polydisc

/-- The regular real polydisc maps are precisely the intrinsic `C^∞` maps, with models the
self models on the source and target real coordinate spaces. -/
def realMapClass : MapClass ℝ where
  IsMap := fun {P Q} f ↦ ContMDiff (modelWithCornersSelf ℝ P.Ambient)
    (modelWithCornersSelf ℝ Q.Ambient) ∞ f
  id_mem _ := contMDiff_id
  comp_mem hf hg := hg.comp hf
  continuous hf := hf.continuous

instance : ConstantMapClass realMapClass where
  const_mem _ _ _ := contMDiff_const

instance : ProductMapClass realMapClass where
  fst_mem P Q := by
    apply (ContMDiff.subtypeVal_comp_iff P.toOpen (productFstFun P Q)).mp
    exact (productLeft P Q).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := modelWithCornersSelf ℝ (product P Q).Ambient))
  snd_mem P Q := by
    apply (ContMDiff.subtypeVal_comp_iff Q.toOpen (productSndFun P Q)).mp
    exact (productRight P Q).contDiff.contMDiff.comp
      (contMDiff_subtype_val (I := modelWithCornersSelf ℝ (product P Q).Ambient))
  lift_mem {R P Q} {f g} hf hg := by
    apply (ContMDiff.subtypeVal_comp_iff (product P Q).toOpen (productLiftFun f g)).mp
    have hf' := (ContMDiff.subtypeVal_comp_iff P.toOpen f).mpr hf
    have hg' := (ContMDiff.subtypeVal_comp_iff Q.toOpen g).mpr hg
    exact (productMerge P Q).contDiff.contMDiff.comp (hf'.prodMk_space hg')

/-- A real point map locally smooth after centered inclusions containing each point is
intrinsically `C^∞`; the target may be any real charted space with its stated model `I`. -/
lemma contMDiff_of_centered_local {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} (P : Polydisc ℝ) (f : P.toOpen → M)
    (hlocal : ∀ x, ∃ (c : P.Ambient) (r : ℝ) (hr : 0 < r)
      (hsub : (centered c r hr).carrier ⊆ P.carrier),
      x ∈ Set.range (centeredInclusionFun P c r hr hsub) ∧
        ContMDiff (modelWithCornersSelf ℝ P.Ambient) I ∞
          (f ∘ centeredInclusionFun P c r hr hsub)) :
    ContMDiff (modelWithCornersSelf ℝ P.Ambient) I ∞ f := by
  intro x
  obtain ⟨c, r, hr, hsub, hx, hreg⟩ := hlocal x
  let e := centeredInclusionFun_isOpenEmbedding P c r hr hsub
  let W : TopologicalSpace.Opens P.toOpen := ⟨Set.range (centeredInclusionFun P c r hr hsub),
    e.isOpen_range⟩
  let y : W := ⟨x, hx⟩
  have hinv := (TopologicalSpace.Opens.isLocalDiffeomorph_inclusion
      (I := modelWithCornersSelf ℝ P.Ambient)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub).contMDiff_toHomeomorph_symm
        (TopologicalSpace.Opens.isOpenEmbedding_of_le hsub)
  have hcomp := hreg.comp hinv
  have hrestrict : ContMDiff (modelWithCornersSelf ℝ P.Ambient) I ∞ (fun z : W ↦ f z.1) :=
    hcomp.congr fun z ↦
      (congrArg f (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply z))).symm
  exact (contMDiffAt_subtype_iff (f := f) (x := y)).mp (hrestrict y)

/-- The inverse predicate for real polydiscs is intrinsic `ContMDiff ∞` regularity of the
inverse on its open range. Centered inclusion inverses satisfy this predicate, and
composing a regular map into such a range with a selected inverse preserves regularity. -/
instance realLocalMapClass : LocalMapClass realMapClass where
  IsInverse := fun {P Q} {f} hf ↦
    let W : TopologicalSpace.Opens Q.toOpen := ⟨Set.range f, hf.isOpen_range⟩
    ContMDiff (M := W) (M' := P.toOpen) (modelWithCornersSelf ℝ Q.Ambient)
      (modelWithCornersSelf ℝ P.Ambient) ∞ hf.toHomeomorph.symm
  local_mem f hlocal := contMDiff_of_centered_local _ f hlocal
  inverse_comp_mem {P Q R} {f} hf {g} hinv hg hRange := by
    let W : TopologicalSpace.Opens Q.toOpen := ⟨Set.range f, hf.isOpen_range⟩
    have hg' : ContMDiff (modelWithCornersSelf ℝ R.Ambient)
        (modelWithCornersSelf ℝ Q.Ambient) ∞ (fun x ↦ (⟨g x, hRange x⟩ : W)) :=
      (ContMDiff.subtypeVal_comp_iff W _).mp hg
    exact hinv.comp hg'
  inclusion_mem P c r hr hsub :=
    contMDiff_inclusion (I := modelWithCornersSelf ℝ P.Ambient)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub
  inclusion_inverse_mem P c r hr hsub :=
    (TopologicalSpace.Opens.isLocalDiffeomorph_inclusion
      (I := modelWithCornersSelf ℝ P.Ambient)
      (U := (centered c r hr).toOpen) (V := P.toOpen) hsub).contMDiff_toHomeomorph_symm
        (TopologicalSpace.Opens.isOpenEmbedding_of_le hsub)

end SyntheticDifferentialGeometry.Smooth

namespace SyntheticDifferentialGeometry

/-- Polydisc bodies with the chosen real smooth regularity theory. -/
abbrev SmoothPolydisc := RegularPolydisc Smooth.realMapClass

namespace SmoothPolydisc

/-- Morphisms between smooth polydiscs correspond to bundled intrinsic `C^∞` maps between
 their open bodies. The forward map keeps the point function; the inverse realizes that function
as a morphism in the chosen regularity category. -/
def homEquiv (P Q : SmoothPolydisc) : (P ⟶ Q) ≃
    ContMDiffMap (modelWithCornersSelf ℝ P.Ambient) (modelWithCornersSelf ℝ Q.Ambient)
      P.toOpen Q.toOpen ∞ where
  toFun f := ⟨f, Polydisc.isMap_hom f⟩
  invFun f := Polydisc.homMk f f.contMDiff
  left_inv _ := Polydisc.hom_ext fun _ ↦ rfl
  right_inv _ := ContMDiffMap.ext fun _ ↦ rfl

/-- The bundled map corresponding to a smooth polydisc morphism has the same values. -/
@[simp]
lemma homEquiv_apply (P Q : SmoothPolydisc) (f : P ⟶ Q) (x : P.toOpen) :
    homEquiv P Q f x = f x := rfl

/-- The morphism corresponding to a bundled smooth body map has the same values. -/
@[simp]
lemma homEquiv_symm_apply (P Q : SmoothPolydisc)
    (f : ContMDiffMap (modelWithCornersSelf ℝ P.Ambient) (modelWithCornersSelf ℝ Q.Ambient)
      P.toOpen Q.toOpen ∞) (x : P.toOpen) : (homEquiv P Q).symm f x = f x := rfl

/-- The smooth-body morphism comparison preserves composition: the image of `f ≫ g`
is the bundled composite of the image of `g` after the image of `f`. -/
@[simp]
lemma homEquiv_comp {P Q R : SmoothPolydisc} (f : P ⟶ Q) (g : Q ⟶ R) :
    homEquiv P R (f ≫ g) = (homEquiv Q R g).comp (homEquiv P Q f) :=
  ContMDiffMap.ext fun _ ↦ rfl

end SmoothPolydisc
end SyntheticDifferentialGeometry
