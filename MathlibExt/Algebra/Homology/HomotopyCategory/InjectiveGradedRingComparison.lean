/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexGradedRing
import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexKInjectiveProduct

/-!
# Actual ring comparison between supplied injective models

Lift the actual augmentation class of one supplied resolution along the augmentation
of the other. K-injective locality constructs both comparison classes. Precomposition
uniqueness proves that their composites are the actual identity classes. Conjugating
raw self cohomology by these classes gives the graded-ring equivalence, using only
the independently descended raw product. No Ext chart or desired ring isomorphism
defines the comparison classes or either ring multiplication.
-/

noncomputable section

universe u v

open CategoryTheory CochainComplex HomComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

private noncomputable def augmentationComparisonClass
    (I J : InjectiveResolution X) : CohomologyClass I.cochainComplex J.cochainComplex 0 :=
  CohomologyClass.liftClassOfQuasiIso I.ι' (CohomologyClass.mk (Cocycle.ofHom J.ι'))

private theorem precomp_augmentationComparisonClass (I J : InjectiveResolution X) :
    CohomologyClass.precomp I.ι' (augmentationComparisonClass I J) =
      CohomologyClass.mk (Cocycle.ofHom J.ι') :=
  CohomologyClass.precomp_liftClassOfQuasiIso I.ι' _

private theorem augmentationComparisonClass_comp_reverse (I J : InjectiveResolution X) :
    (augmentationComparisonClass I J).comp (augmentationComparisonClass J I) (zero_add 0) =
      CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex)) := by
  apply (CohomologyClass.precomp_bijective_of_quasiIso
    (L := I.cochainComplex) I.ι' 0).injective
  rw [CohomologyClass.precomp_product, precomp_augmentationComparisonClass,
    CohomologyClass.mk_ofHom_comp, precomp_augmentationComparisonClass]
  rw [← CohomologyClass.mk_ofHom_comp I.ι', CohomologyClass.comp_mk_id]

private theorem comparison_sandwich (I J : InjectiveResolution X) {n : ℤ}
    (α : CohomologyClass I.cochainComplex I.cochainComplex n) :
    (augmentationComparisonClass I J).comp
        ((augmentationComparisonClass J I).comp α (zero_add n)) (zero_add n) = α := by
  rw [← CohomologyClass.comp_assoc (augmentationComparisonClass I J)
    (augmentationComparisonClass J I) α (zero_add 0) (zero_add n)
      (show 0 + 0 + n = n by omega),
    augmentationComparisonClass_comp_reverse, CohomologyClass.mk_id_comp]

private noncomputable def comparisonConjugationAddHom
    (I J : InjectiveResolution X) (n : ℤ) :
    CohomologyClass I.cochainComplex I.cochainComplex n →+
      CohomologyClass J.cochainComplex J.cochainComplex n :=
  AddMonoidHom.mk'
    (fun α =>
      ((augmentationComparisonClass J I).comp α (zero_add n)).comp
        (augmentationComparisonClass I J) (add_zero n))
    (by
      intro α β
      rw [CohomologyClass.comp_add, CohomologyClass.add_comp])

private theorem comparisonConjugation_comp (I J : InjectiveResolution X)
    {a b c : ℤ}
    (α : CohomologyClass I.cochainComplex I.cochainComplex a)
    (β : CohomologyClass I.cochainComplex I.cochainComplex b) (h : a + b = c) :
    comparisonConjugationAddHom I J c (α.comp β h) =
      (comparisonConjugationAddHom I J a α).comp
        (comparisonConjugationAddHom I J b β) h := by
  let f := augmentationComparisonClass I J
  let g := augmentationComparisonClass J I
  symm
  change ((g.comp α (zero_add a)).comp f (add_zero a)).comp
      ((g.comp β (zero_add b)).comp f (add_zero b)) h =
    (g.comp (α.comp β h) (zero_add c)).comp f (add_zero c)
  calc
    ((g.comp α (zero_add a)).comp f (add_zero a)).comp
        ((g.comp β (zero_add b)).comp f (add_zero b)) h =
      (((g.comp α (zero_add a)).comp f (add_zero a)).comp
        (g.comp β (zero_add b)) h).comp f (add_zero c) :=
      (CohomologyClass.comp_assoc
        ((g.comp α (zero_add a)).comp f (add_zero a))
        (g.comp β (zero_add b)) f h (add_zero b)
        (show a + b + 0 = c by omega)).symm
    _ = ((g.comp α (zero_add a)).comp
          (f.comp (g.comp β (zero_add b)) (zero_add b)) h).comp f (add_zero c) := by
      exact congrArg (fun σ => σ.comp f (add_zero c))
        (CohomologyClass.comp_assoc (g.comp α (zero_add a)) f
          (g.comp β (zero_add b)) (add_zero a) (zero_add b)
          (show a + 0 + b = c by omega))
    _ = ((g.comp α (zero_add a)).comp β h).comp f (add_zero c) := by
      rw [show f.comp (g.comp β (zero_add b)) (zero_add b) = β from
        comparison_sandwich I J β]
    _ = (g.comp (α.comp β h) (zero_add c)).comp f (add_zero c) := by
      exact congrArg (fun σ => σ.comp f (add_zero c))
        (CohomologyClass.comp_assoc g α β (zero_add a) h
          (show 0 + a + b = c by omega))

private theorem comparisonConjugation_unit (I J : InjectiveResolution X) :
    comparisonConjugationAddHom I J 0
        (CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex))) =
      CohomologyClass.mk (Cocycle.ofHom (𝟙 J.cochainComplex)) := by
  change ((augmentationComparisonClass J I).comp
    (CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex))) (zero_add 0)).comp
      (augmentationComparisonClass I J) (add_zero 0) = _
  rw [CohomologyClass.comp_mk_id, augmentationComparisonClass_comp_reverse]

private theorem comparisonConjugation_reverse (I J : InjectiveResolution X) {n : ℤ}
    (α : CohomologyClass I.cochainComplex I.cochainComplex n) :
    comparisonConjugationAddHom J I n (comparisonConjugationAddHom I J n α) = α := by
  let f := augmentationComparisonClass I J
  let g := augmentationComparisonClass J I
  change (f.comp ((g.comp α (zero_add n)).comp f (add_zero n)) (zero_add n)).comp
    g (add_zero n) = α
  rw [← CohomologyClass.comp_assoc f (g.comp α (zero_add n)) f
    (zero_add n) (add_zero n) (show 0 + n + 0 = n by omega)]
  rw [show f.comp (g.comp α (zero_add n)) (zero_add n) = α from comparison_sandwich I J α]
  rw [CohomologyClass.comp_assoc α f g (add_zero n) (zero_add 0)
    (show n + 0 + 0 = n by omega), augmentationComparisonClass_comp_reverse,
    CohomologyClass.comp_mk_id]

/-- Two supplied injective resolutions have an actual graded-ring comparison.
Both degree-zero comparison classes are earned from their actual augmentations and
K-injective locality before the raw conjugation map is constructed. -/
noncomputable def modelGradedRingHom (I J : InjectiveResolution X) :
    (⨁ n : ℤ, CohomologyClass I.cochainComplex I.cochainComplex n) →+*
      ⨁ n : ℤ, CohomologyClass J.cochainComplex J.cochainComplex n :=
  DirectSum.toSemiring
    (fun n =>
      (DirectSum.of (fun n : ℤ => CohomologyClass J.cochainComplex J.cochainComplex n) n).comp
        (comparisonConjugationAddHom I J n))
    (by
      change DirectSum.of _ 0 (comparisonConjugationAddHom I J 0
        (CohomologyClass.mk (Cocycle.ofHom (𝟙 I.cochainComplex)))) =
        DirectSum.of _ 0 (CohomologyClass.mk (Cocycle.ofHom (𝟙 J.cochainComplex)))
      rw [comparisonConjugation_unit])
    (by
      intro a b α β
      change DirectSum.of _ (a + b)
          (comparisonConjugationAddHom I J (a + b) (β.comp α (add_comm b a))) =
        DirectSum.of _ a (comparisonConjugationAddHom I J a α) *
          DirectSum.of _ b (comparisonConjugationAddHom I J b β)
      rw [DirectSum.of_mul_of, comparisonConjugation_comp])

private theorem modelGradedRingHom_of_component (I J : InjectiveResolution X) (n : ℤ)
    (α : CohomologyClass I.cochainComplex I.cochainComplex n) :
    modelGradedRingHom I J
        (DirectSum.of (fun k : ℤ => CohomologyClass I.cochainComplex I.cochainComplex k) n α) =
      DirectSum.of (fun k : ℤ => CohomologyClass J.cochainComplex J.cochainComplex k) n
        (comparisonConjugationAddHom I J n α) := by
  simp only [modelGradedRingHom, DirectSum.toSemiring, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply]

private theorem modelGradedRingHom_reverse (I J : InjectiveResolution X) :
    Function.LeftInverse (modelGradedRingHom J I) (modelGradedRingHom I J) := by
  intro x
  refine DirectSum.induction_on x (by simp) (fun n α => ?_)
    (fun x y hx hy => ?_)
  · rw [modelGradedRingHom_of_component, modelGradedRingHom_of_component,
      comparisonConjugation_reverse]
  · rw [map_add, map_add, hx, hy]

/-- The independently constructed comparison classes give a graded-ring equivalence
between two actual injective models. No Ext carrier or expected ring equivalence is
an input to the construction. -/
noncomputable def modelGradedRingEquiv (I J : InjectiveResolution X) :
    (⨁ n : ℤ, CohomologyClass I.cochainComplex I.cochainComplex n) ≃+*
      ⨁ n : ℤ, CohomologyClass J.cochainComplex J.cochainComplex n where
  toFun := modelGradedRingHom I J
  invFun := modelGradedRingHom J I
  left_inv := modelGradedRingHom_reverse I J
  right_inv := modelGradedRingHom_reverse J I
  map_mul' := (modelGradedRingHom I J).map_mul
  map_add' := (modelGradedRingHom I J).map_add

/-- The computed homogeneous model comparison uses the two actual augmentation
lifts and raw composition, in the original integer degree. -/
@[simp]
theorem modelGradedRingEquiv_of (I J : InjectiveResolution X) (n : ℤ)
    (α : CohomologyClass I.cochainComplex I.cochainComplex n) :
    modelGradedRingEquiv I J
        (DirectSum.of (fun k : ℤ => CohomologyClass I.cochainComplex I.cochainComplex k) n α) =
      DirectSum.of (fun k : ℤ => CohomologyClass J.cochainComplex J.cochainComplex k) n
        (((CohomologyClass.liftClassOfQuasiIso J.ι'
          (CohomologyClass.mk (Cocycle.ofHom I.ι'))).comp α (zero_add n)).comp
            (CohomologyClass.liftClassOfQuasiIso I.ι'
              (CohomologyClass.mk (Cocycle.ofHom J.ι'))) (add_zero n)) :=
  modelGradedRingHom_of_component I J n α

end CategoryTheory.InjectiveResolution
