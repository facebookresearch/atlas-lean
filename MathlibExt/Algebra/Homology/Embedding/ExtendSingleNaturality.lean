/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single

/-!
# Naturality of the original native extended single

The existing native single-extension Iso is natural in the original
coefficient object. Its inverse square follows from the original
component readers in the supported degree; all other source or
target components are the native zero objects. This packages the
same native object Isos as a functor comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uI uI'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
    {ι : Type uI} {ι' : Type uI'} [DecidableEq ι] [DecidableEq ι']
    {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (i : ι) (i' : ι') (hi : e.f i = i')

/-- The actual inverse single-extension reader retains the original coefficient map. -/
@[reassoc]
theorem extendSingleIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    (single C c' i').map f ≫ (extendSingleIso e Y i i' hi).inv =
      (extendSingleIso e X i i' hi).inv ≫ extendMap ((single C c i).map f) e := by
  apply HomologicalComplex.hom_ext
  intro j'
  by_cases hj' : ∃ j, e.f j = j'
  · obtain ⟨j, himage⟩ := hj'
    by_cases hji : j = i
    · subst j
      have he : j' = i' := himage.symm.trans hi
      subst j'
      simp only [HomologicalComplex.comp_f, single_map_f_self,
        extendSingleIso_inv_f, extendMap_f _ _ hi, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    · have hn : j' ≠ i' := by
        intro h
        exact hji (e.injective_f (himage.trans (h.trans hi.symm)))
      exact (isZero_single_obj_X c' i' X j' hn).eq_of_src _ _
  · exact (((single C c i).obj Y).isZero_extend_X e j' (by simpa using hj')).eq_of_tgt _ _

/-- The same native extended-single objects form a natural functor comparison. -/
def extendSingleFunctorIso :
    single C c i ⋙ e.extendFunctor C ≅ single C c' i' :=
  NatIso.ofComponents (fun X => extendSingleIso e X i i' hi) (by
    intro X Y f
    apply (cancel_epi (extendSingleIso e X i i' hi).inv).mp
    apply (cancel_mono (extendSingleIso e Y i i' hi).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    exact (extendSingleIso_inv_naturality e i i' hi f).symm)

end HomologicalComplex
