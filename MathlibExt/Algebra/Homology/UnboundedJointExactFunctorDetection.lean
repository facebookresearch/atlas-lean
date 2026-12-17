/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import MathlibExt.Algebra.Homology.UnboundedExactFunctorFamilies

/-!
# Joint exact coefficient detection of ordinary unbounded complexes

The native jointly conservative exact-family criterion applies to arbitrary
complex shapes and arbitrary diagram families. Each coefficient functor may
detect different data; no individual faithfulness or derived category is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe uC vC uD vD uI uJ uS vS

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {J : Type uJ} {D : J → Type uD} [∀ j, Category.{vD} (D j)]
    [∀ j, Abelian (D j)] (F : ∀ j, C ⥤ D j)
    [∀ j, (F j).Additive]
    [∀ j, PreservesFiniteLimits (F j)] [∀ j, PreservesFiniteColimits (F j)]
    (hF : JointlyReflectIsomorphisms F)
    {I : Type uI} {c : ComplexShape I}
    {S : Type uS} [Category.{vS} S]

/-- **Joint exact coefficient detection in one ordinary degree.**

For exact additive \(F_j:C\to D_j\) jointly reflecting isomorphisms, any original
complex \(K\) is exact at \(i\) iff every \(F_{j,c}K\) is exact at \(i\).

Source: derived here.
-/
theorem exactAt_iff_joint_exact_coefficients
    (K : HomologicalComplex C c) (i : I) :
    K.ExactAt i ↔ ∀ j : J, (((F j).mapHomologicalComplex c).obj K).ExactAt i :=
  hF.exactAt_iff K i

/-- **Joint exact coefficient detection of ordinary homology vanishing.**

For the same coefficient family and arbitrary \(K\),
\(H_iK=0\iff\forall j,\ H_i(F_{j,c}K)=0\).

Source: derived here.
-/
theorem homology_isZero_iff_joint_exact_coefficients
    (K : HomologicalComplex C c) (i : I) :
    IsZero (K.homology i) ↔
      ∀ j : J, IsZero ((((F j).mapHomologicalComplex c).obj K).homology i) := by
  rw [← exactAt_iff_isZero_homology]
  simpa only [exactAt_iff_isZero_homology] using
    exactAt_iff_joint_exact_coefficients F hF K i

/-- **Joint exact coefficient detection of ordinary acyclicity.**

For possibly unbounded \(K\),
\(K\text{ acyclic}\iff\forall j,\ F_{j,c}K\text{ acyclic}\).

Source: derived here.
-/
theorem acyclic_iff_joint_exact_coefficients (K : HomologicalComplex C c) :
    K.Acyclic ↔ ∀ j : J, (((F j).mapHomologicalComplex c).obj K).Acyclic := by
  simp only [acyclic_iff, exactAt_iff_joint_exact_coefficients F hF]
  exact forall_comm

/-- **Joint exact coefficient detection of original quasi-isomorphisms.**

For an original \(f:K\to L\),
\(f\in\mathrm{QI}\iff\forall j,\ F_{j,c}(f)\in\mathrm{QI}\).

Source: derived here.
-/
theorem quasiIso_iff_joint_exact_coefficients
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    QuasiIso f ↔ ∀ j : J, QuasiIso (((F j).mapHomologicalComplex c).map f) :=
  hF.quasiIso_iff f

/-- **Joint exact coefficient detection in one morphism degree.**

For an original \(f:K\to L\),
\(f\in\mathrm{QI}_i\iff\forall j,\ F_{j,c}(f)\in\mathrm{QI}_i\).

Source: derived here.
-/
theorem quasiIsoAt_iff_joint_exact_coefficients
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    QuasiIsoAt f i ↔
      ∀ j : J, QuasiIsoAt (((F j).mapHomologicalComplex c).map f) i :=
  hF.quasiIsoAt_iff f i

/-- **Joint exact coefficient detection of an arbitrary diagram.**

For \(A:S\to\mathrm{Complex}_c(C)\) and degrees \(i:S\to I\),
\((\forall s,\ H_{i(s)}A_s=0)
 \iff(\forall j,s,\ H_{i(s)}(F_{j,c}A_s)=0)\).

Source: derived here.
-/
theorem family_homology_isZero_iff_joint_exact_coefficients
    (A : S ⥤ HomologicalComplex C c) (i : S → I) :
    (∀ s : S, IsZero ((A.obj s).homology (i s))) ↔
      ∀ j : J, ∀ s : S,
        IsZero ((((F j).mapHomologicalComplex c).obj (A.obj s)).homology (i s)) := by
  simp only [homology_isZero_iff_joint_exact_coefficients F hF]
  exact forall_comm

/-- **Joint exact coefficient detection of an original diagram transformation.**

For an original \(\theta:A\to B\),
\((\forall s,\ \theta_s\in\mathrm{QI})
 \iff(\forall j,s,\ F_{j,c}(\theta_s)\in\mathrm{QI})\).

Source: derived here.
-/
theorem family_quasiIso_iff_joint_exact_coefficients
    {A B : S ⥤ HomologicalComplex C c} (θ : A ⟶ B) :
    (∀ s : S, QuasiIso (θ.app s)) ↔
      ∀ j : J, ∀ s : S, QuasiIso (((F j).mapHomologicalComplex c).map (θ.app s)) := by
  simp only [quasiIso_iff_joint_exact_coefficients F hF]
  exact forall_comm

end HomologicalComplex
