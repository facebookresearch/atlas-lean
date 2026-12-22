/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesAdjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The actual unit and monic counit of the single-to-cycles adjunction

**Mathematical context.**
The ambient categories carry the native zero morphisms and homology objects required by the
displayed functors. Complex shapes and degrees are arbitrary, including self-loops. Singles use
a native zero object; cycles are outgoing kernels and opcycles are incoming cokernels.

The local preservation assumptions in the statements apply only to their actual chosen kernel,
cokernel, limit or colimit diagrams; no ambient completeness is required.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [CategoryWithHomology C]
variable {ι : Type w} [DecidableEq ι] (c : ComplexShape ι) (i : ι)

/-- **Native full faithfulness supplies the inverse; its actual map keeps the cycle inclusion.**
Let C have zero morphisms, a zero object and native homology for all complexes. For any shape c
and degree i, S_i is the native single and Z_i the outgoing kernel with inclusion ι_K.
Native full faithfulness supplies the inverse; its actual map keeps the cycle inclusion.
\[ \eta_A^{-1}=s_A\circ\iota_{S_iA} \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
lemma singleCyclesAdjunction_unit_inv (A : C) :
    inv ((singleCyclesAdjunction C c i).unit.app A) =
      ((single C c i).obj A).iCycles i ≫ (singleObjXSelf c i A).hom := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [← Category.assoc, singleCyclesAdjunction_unit_iCycles, Iso.inv_hom_id]

/-- **The actual counit is monic without an exactness or completeness assumption on the
category.**
Let C have zero morphisms, a zero object and native homology for all complexes. For any shape c
and degree i, S_i is the native single and Z_i the outgoing kernel with inclusion ι_K.
The actual counit is monic without an exactness or completeness assumption on the category.
\[ \varepsilon_K:S_i(Z_iK)\longrightarrow K\quad\text{is monic} \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma singleCyclesAdjunction_counit_mono (K : HomologicalComplex C c) :
    Mono ((singleCyclesAdjunction C c i).counit.app K) := by
  refine ⟨fun {X} f g h => ?_⟩
  apply to_single_hom_ext
  letI : Mono (((singleCyclesAdjunction C c i).counit.app K).f i) := by
    rw [singleCyclesAdjunction_counit_f]
    infer_instance
  apply (cancel_mono (((singleCyclesAdjunction C c i).counit.app K).f i)).1
  simpa only [HomologicalComplex.comp_f] using congrArg (fun a => a.f i) h

/-- **The actual counit is invertible precisely for a supported zero-differential complex.**
Let C have zero morphisms, a zero object and native homology for all complexes. For any shape c
and degree i, S_i is the native single and Z_i the outgoing kernel with inclusion ι_K.
The actual counit is invertible precisely for a supported zero-differential complex.
\[ \varepsilon_K\text{ is invertible}\iff d_{i,\operatorname{next}(i)}=0\ \land\ K_j=0\ (j\ne i) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma singleCyclesAdjunction_counit_isIso_iff (K : HomologicalComplex C c) :
    IsIso ((singleCyclesAdjunction C c i).counit.app K) ↔
      K.d i (c.next i) = 0 ∧ ∀ j, j ≠ i → IsZero (K.X j) := by
  constructor
  · intro h
    letI := h
    have hcycles : IsIso (K.iCycles i) := by
      let e : K.cycles i ≅ K.X i :=
        (singleObjXSelf c i (K.cycles i)).symm ≪≫
          (eval C c i).mapIso (asIso ((singleCyclesAdjunction C c i).counit.app K))
      have he : e.hom = K.iCycles i := by
        change (singleObjXSelf c i (K.cycles i)).inv ≫
          ((singleCyclesAdjunction C c i).counit.app K).f i = K.iCycles i
        rw [singleCyclesAdjunction_counit_f, Iso.inv_hom_id_assoc]
      rw [← he]
      infer_instance
    letI := hcycles
    refine ⟨?_, ?_⟩
    · apply (cancel_epi (K.iCycles i)).1
      simp only [iCycles_d, CategoryTheory.Limits.comp_zero]
    · intro j hj
      exact (isZero_single_obj_X c i (K.cycles i) j hj).of_iso
        ((eval C c j).mapIso
          (asIso ((singleCyclesAdjunction C c i).counit.app K))).symm
  · rintro ⟨hd, hzero⟩
    letI : ∀ j, IsIso (((singleCyclesAdjunction C c i).counit.app K).f j) := by
      intro j
      by_cases hj : j = i
      · subst j
        letI : IsIso (K.iCycles i) := K.isIso_iCycles i (c.next i) rfl hd
        rw [singleCyclesAdjunction_counit_f]
        infer_instance
      · exact (isZero_single_obj_X c i (K.cycles i) j hj).isIso (hzero j hj) _
    exact Hom.isIso_of_components _

end HomologicalComplex
