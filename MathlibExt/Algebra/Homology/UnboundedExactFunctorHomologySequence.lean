/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.UnboundedExactFunctorDetection
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Ordinary unbounded homology sequences detected by faithful exact functors

The native long exact sequence retains the original connecting morphism of
an ordinary short exact sequence of complexes. Faithful exact coefficient
functors detect its homology-vanishing hypotheses. The sequence and every
complex can be unbounded.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Faithful]
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- **Faithful exact detection of the three original homology objects.**

For an original short exact sequence \(0\to K_1\to K_2\to K_3\to0\),
the degree \(i\) vanishing of all three mapped homology objects is equivalent
to vanishing of all three original homology objects.

Source: derived here.
-/
theorem shortExact_homology_isZero_iff (i : I) :
    (IsZero (((F.mapHomologicalComplex c).obj S.X₁).homology i) ∧
      IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology i) ∧
      IsZero (((F.mapHomologicalComplex c).obj S.X₃).homology i)) ↔
    (IsZero (S.X₁.homology i) ∧ IsZero (S.X₂.homology i) ∧ IsZero (S.X₃.homology i)) := by
  rw [CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful,
    CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful,
    CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful]

/-- **Original middle homology vanishes when both endpoints vanish.**

For any ordinary short exact sequence, \(H_iK_1=H_iK_3=0\) implies \(H_iK_2=0\).

Source: derived here.
-/
theorem shortExact_middle_homology_isZero (i : I)
    (h₁ : IsZero (S.X₁.homology i)) (h₃ : IsZero (S.X₃.homology i)) :
    IsZero (S.X₂.homology i) :=
  (hS.homology_exact₂ i).isZero_of_both_isZero h₁ h₃

/-- **Mapped endpoint homology detects vanishing of the original middle.**

For faithful exact \(F:C\to D\), if the two mapped endpoint homology objects
vanish in degree \(i\), then the original middle homology object vanishes there.

Source: derived here.
-/
theorem shortExact_middle_homology_isZero_of_mapped_endpoints (i : I)
    (h₁ : IsZero (((F.mapHomologicalComplex c).obj S.X₁).homology i))
    (h₃ : IsZero (((F.mapHomologicalComplex c).obj S.X₃).homology i)) :
    IsZero (S.X₂.homology i) := by
  exact shortExact_middle_homology_isZero hS i
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i S.X₁).1 h₁)
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i S.X₃).1 h₃)

/-- **Original connecting morphism is monic under detected middle vanishing.**

For \(c(i,j)\), vanishing of \(H_i(F_cK_2)\) makes the actual native
\(\delta:H_iK_3\to H_jK_1\) monic.

Source: derived here.
-/
theorem shortExact_mono_delta_of_mapped_middle
    (i j : I) (hij : c.Rel i j)
    (hi : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology i)) :
    Mono (hS.δ i j hij) :=
  hS.mono_δ i j hij
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i S.X₂).1 hi)

/-- **Original connecting morphism is epic under detected middle vanishing.**

For \(c(i,j)\), vanishing of \(H_j(F_cK_2)\) makes the actual native
\(\delta:H_iK_3\to H_jK_1\) epic.

Source: derived here.
-/
theorem shortExact_epi_delta_of_mapped_middle
    (i j : I) (hij : c.Rel i j)
    (hj : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology j)) :
    Epi (hS.δ i j hij) :=
  hS.epi_δ i j hij
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c j S.X₂).1 hj)

/-- **Original connecting isomorphism from mapped middle acyclicity.**

For \(c(i,j)\), if \(H_i(F_cK_2)=H_j(F_cK_2)=0\), the actual original
\(\delta:H_iK_3\to H_jK_1\) is invertible.

Source: derived here.
-/
theorem shortExact_isIso_delta_of_mapped_middle
    (i j : I) (hij : c.Rel i j)
    (hi : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology i))
    (hj : IsZero (((F.mapHomologicalComplex c).obj S.X₂).homology j)) :
    IsIso (hS.δ i j hij) :=
  hS.isIso_δ i j hij
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i S.X₂).1 hi)
    ((CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c j S.X₂).1 hj)

/-- **Actual original connecting isomorphism for an acyclic mapped middle.**

For an acyclic \(F_cK_2\) and \(c(i,j)\), native \(\delta\) is the homology
isomorphism \(H_iK_3\simeq H_jK_1\).

Source: derived here.
-/
def shortExact_deltaIso_of_mapped_acyclic
    (h₂ : ((F.mapHomologicalComplex c).obj S.X₂).Acyclic)
    (i j : I) (hij : c.Rel i j) : S.X₃.homology i ≅ S.X₁.homology j :=
  letI := shortExact_isIso_delta_of_mapped_middle F hS i j hij
    ((h₂ i).isZero_homology) ((h₂ j).isZero_homology)
  asIso (hS.δ i j hij)

/-- **Forward map of the detected original connecting isomorphism.**

The computed isomorphism retains exactly the original native map:
\((\delta\mathrm{Iso})_{\mathrm{hom}}=\delta\).

Source: derived here.
-/
@[simp]
theorem shortExact_deltaIso_of_mapped_acyclic_hom
    (h₂ : ((F.mapHomologicalComplex c).obj S.X₂).Acyclic)
    (i j : I) (hij : c.Rel i j) :
    (shortExact_deltaIso_of_mapped_acyclic F hS h₂ i j hij).hom = hS.δ i j hij :=
  rfl

/-- **Original middle acyclicity from original endpoint acyclicity.**

For any ordinary short exact sequence, acyclic \(K_1,K_3\) imply acyclic \(K_2\).

Source: derived here.
-/
theorem shortExact_middle_acyclic
    (h₁ : S.X₁.Acyclic) (h₃ : S.X₃.Acyclic) : S.X₂.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact shortExact_middle_homology_isZero hS i
    ((h₁ i).isZero_homology) ((h₃ i).isZero_homology)

/-- **Original middle acyclicity from mapped endpoint acyclicity.**

For faithful exact \(F:C\to D\), acyclic \(F_cK_1,F_cK_3\) imply acyclic \(K_2\).

Source: derived here.
-/
theorem shortExact_middle_acyclic_of_mapped_endpoints
    (h₁ : ((F.mapHomologicalComplex c).obj S.X₁).Acyclic)
    (h₃ : ((F.mapHomologicalComplex c).obj S.X₃).Acyclic) : S.X₂.Acyclic := by
  exact shortExact_middle_acyclic hS
    ((acyclic_map_iff_of_faithful_preservesHomology F S.X₁).1 h₁)
    ((acyclic_map_iff_of_faithful_preservesHomology F S.X₃).1 h₃)

end HomologicalComplex
