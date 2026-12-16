/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The original epimorphic unit and invertible counit of opcycles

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

/-- **The actual native counit inverse retains the original incoming projection.**
Let C have zero morphisms, a zero object and native homology. For any shape c and degree i, S_i
is the native single and Q_i the incoming cokernel with projection p_K.
The actual native counit inverse retains the original incoming projection.
\[ \varepsilon_A^{-1}=p_{S_iA}\circ s_A^{-1} \]
Here $s_A:(S_i A)_i\xrightarrow{\sim}A$ is the canonical single-degree identification.
**Source:** Derived here from native single and cycle component equations.
-/
lemma opcyclesSingleAdjunction_counit_inv (A : C) :
    inv ((opcyclesSingleAdjunction C c i).counit.app A) =
      (singleObjXSelf c i A).inv ≫ ((single C c i).obj A).pOpcycles i := by
  apply IsIso.inv_eq_of_inv_hom_id
  rw [Category.assoc, opcyclesSingleAdjunction_pOpcycles_counit, Iso.inv_hom_id]

/-- **The actual unit is epimorphic as a map of original complexes.**
Let C have zero morphisms, a zero object and native homology. For any shape c and degree i, S_i
is the native single and Q_i the incoming cokernel with projection p_K.
The actual unit is epimorphic as a map of original complexes.
\[ \eta_K:K\longrightarrow S_i(Q_iK)\quad\text{is epic} \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma opcyclesSingleAdjunction_unit_epi (K : HomologicalComplex C c) :
    Epi ((opcyclesSingleAdjunction C c i).unit.app K) := by
  refine ⟨fun {X} f g h => ?_⟩
  apply from_single_hom_ext
  letI : Epi (((opcyclesSingleAdjunction C c i).unit.app K).f i) := by
    rw [opcyclesSingleAdjunction_unit_f]
    infer_instance
  apply (cancel_epi (((opcyclesSingleAdjunction C c i).unit.app K).f i)).1
  simpa only [HomologicalComplex.comp_f] using congrArg (fun a => a.f i) h

/-- **The actual incoming-cokernel unit is invertible precisely for a supported zero-input
complex.**
Let C have zero morphisms, a zero object and native homology. For any shape c and degree i, S_i
is the native single and Q_i the incoming cokernel with projection p_K.
The actual incoming-cokernel unit is invertible precisely for a supported zero-input complex.
\[ \eta_K\text{ is invertible}\iff d_{\operatorname{prev}(i),i}=0\ \land\ K_j=0\ (j\ne i) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma opcyclesSingleAdjunction_unit_isIso_iff (K : HomologicalComplex C c) :
    IsIso ((opcyclesSingleAdjunction C c i).unit.app K) ↔
      K.d (c.prev i) i = 0 ∧ ∀ j, j ≠ i → IsZero (K.X j) := by
  constructor
  · intro h
    letI := h
    have hopcycles : IsIso (K.pOpcycles i) := by
      let e : K.X i ≅ K.opcycles i :=
        (eval C c i).mapIso (asIso ((opcyclesSingleAdjunction C c i).unit.app K)) ≪≫
          singleObjXSelf c i (K.opcycles i)
      have he : e.hom = K.pOpcycles i := by
        change ((opcyclesSingleAdjunction C c i).unit.app K).f i ≫
          (singleObjXSelf c i (K.opcycles i)).hom = K.pOpcycles i
        rw [opcyclesSingleAdjunction_unit_f, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      rw [← he]
      infer_instance
    letI := hopcycles
    refine ⟨?_, ?_⟩
    · apply (cancel_mono (K.pOpcycles i)).1
      simp only [d_pOpcycles, CategoryTheory.Limits.zero_comp]
    · intro j hj
      exact (isZero_single_obj_X c i (K.opcycles i) j hj).of_iso
        ((eval C c j).mapIso (asIso ((opcyclesSingleAdjunction C c i).unit.app K)))
  · rintro ⟨hd, hzero⟩
    letI : ∀ j, IsIso (((opcyclesSingleAdjunction C c i).unit.app K).f j) := by
      intro j
      by_cases hj : j = i
      · subst j
        letI : IsIso (K.pOpcycles i) := K.isIso_pOpcycles (c.prev i) i rfl hd
        rw [opcyclesSingleAdjunction_unit_f]
        infer_instance
      · exact (hzero j hj).isIso (isZero_single_obj_X c i (K.opcycles i) j hj) _
    exact Hom.isIso_of_components _

end HomologicalComplex
