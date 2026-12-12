/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.LiftedRankOneCokernelNaturality
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ThreeNormCokernel

/-!
# The actual H2 norm in the constructed rank-one cokernel

The native boundary norm is transported through the already-constructed
evaluation and cokernel charts. Its coefficient square uses those actual
maps. Neither cohomology exactness nor a final isomorphism is a premise.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]
variable (V : ModuleCat.{v} k) (g : G) (hg : g ^ 3 = 1)

/-- The native H2 norm is a class in the actual lifted rank-one cokernel. -/
def threeNormH2RankOne : H2 (Rep.trivial k G V) ⟶
    cokernel ((ModuleCat.liftedRankOneHomFunctor k).map (threeCoefficientMap V)) :=
  threeNormH2 V g hg ≫
    ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient V)).inv ≫
      (ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap V)).inv

/-- The constructed transport retains the original norm map. -/
@[reassoc]
lemma threeNormH2RankOne_chart_evaluation :
    threeNormH2RankOne V g hg ≫
        (ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap V)).hom ≫
          ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient V)).hom =
      threeNormH2 V g hg := by
  simp only [threeNormH2RankOne, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Its unit reader is the original concrete quotient of the cochain norm. -/
lemma threeNormH2RankOne_π_unit (z : cocycles₂ (Rep.trivial k G V)) :
    ((((ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap V)).hom).hom
      ((threeNormH2RankOne V g hg).hom ((H2π (Rep.trivial k G V)).hom z))).hom
        (ULift.up (1 : k))).down =
      (ModuleCat.cokernelCocone (threeCoefficientMap V)).π.hom
        (threeCochainNorm V g z.val) := by
  have he := congrArg
    (fun f : H2 (Rep.trivial k G V) ⟶
      (ModuleCat.uliftFunctor.{u, v} k).obj (threeCoefficientQuotient V) =>
        (f.hom ((H2π (Rep.trivial k G V)).hom z)).down)
    (threeNormH2RankOne_chart_evaluation V g hg)
  have hn := threeNormH2_π_apply V g hg z
  have hunit :
      ((((ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap V)).hom).hom
        ((threeNormH2RankOne V g hg).hom ((H2π (Rep.trivial k G V)).hom z))).hom
          (ULift.up (1 : k))).down =
      ((threeNormH2 V g hg).hom ((H2π (Rep.trivial k G V)).hom z)).down := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.liftedRankOneHomLinearEquiv_apply] using he
  exact hunit.trans hn

variable {V} {W : ModuleCat.{v} k}

private lemma rankOneEvaluation_factor (q : threeCoefficientQuotient V ⟶ threeCoefficientQuotient W) :
    ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient V)).inv ≫
        (ModuleCat.liftedRankOneHomFunctor k).map q ≫
          ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient W)).hom =
      (ModuleCat.uliftFunctor.{u, v} k).map q := by
  rw [(ModuleCat.liftedRankOneEvaluationIso k).hom.naturality q]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Noninvertible coefficient maps retain the actual native H2 and rank-one factor maps. -/
lemma threeNormH2RankOne_naturality (f : V ⟶ W) :
    threeNormH2RankOne V g hg ≫
      cokernel.map ((ModuleCat.liftedRankOneHomFunctor k).map (threeCoefficientMap V))
        ((ModuleCat.liftedRankOneHomFunctor k).map (threeCoefficientMap W))
        ((ModuleCat.liftedRankOneHomFunctor k).map f)
        ((ModuleCat.liftedRankOneHomFunctor k).map f)
        (by rw [← Functor.map_comp, threeCoefficientMap_square, Functor.map_comp]) =
      map (MonoidHom.id G) ((Rep.trivialFunctor k G).map f) 2 ≫
        threeNormH2RankOne W g hg := by
  let e := ((ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap W)).hom ≫
    ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient W)).hom)
  apply (cancel_mono e).1
  dsimp only [e]
  simp only [Category.assoc]
  rw [← Category.assoc _ (ModuleCat.liftedRankOneCokernelChart k (threeCoefficientMap W)).hom
      ((ModuleCat.liftedRankOneEvaluationIso k).app (threeCoefficientQuotient W)).hom,
    ModuleCat.liftedRankOneCokernelChart_naturality k
      (threeCoefficientMap V) (threeCoefficientMap W) f f (threeCoefficientMap_square f)]
  simp only [threeNormH2RankOne, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [rankOneEvaluation_factor, threeNormH2_naturality]

end groupCohomology
