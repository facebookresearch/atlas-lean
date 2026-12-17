/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.UnboundedExactFunctorDetection

/-!
# Ordinary unbounded homology detection in arbitrary diagrams

Faithful exact functors detect original degreewise homology, exactness and
quasi-isomorphisms in arbitrary families. The complex shape, diagram category,
and selected degrees are independent; no global support condition is imposed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe uC vC uD vD uI uS vS uT vT

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    {S : Type uS} [Category.{vS} S] {T : Type uT} [Category.{vT} T]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Faithful]

/-- **Arbitrary family homology detected at varying degrees.**

For faithful additive homology-preserving \(F:C\to D\), an arbitrary diagram
\(A:S\to\mathrm{Complex}_c(C)\), and \(i:S\to I\),
\((\forall s,\ H_{i(s)}(F_cA_s)=0)\iff(\forall s,\ H_{i(s)}A_s=0)\).

Source: derived here.
-/
theorem family_homology_isZero_iff
    (A : S ⥤ HomologicalComplex C c) (i : S → I) :
    (∀ s : S, IsZero (((F.mapHomologicalComplex c).obj (A.obj s)).homology (i s))) ↔
      ∀ s : S, IsZero ((A.obj s).homology (i s)) :=
  forall_congr' (fun s =>
    CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c (i s) (A.obj s))

/-- **Ordinary exactness detected at varying family degrees.**

For the same diagram and degree function,
\((\forall s,\ F_cA_s\text{ exact at }i(s))
 \iff(\forall s,\ A_s\text{ exact at }i(s))\).

Source: derived here.
-/
theorem family_exactAt_iff
    (A : S ⥤ HomologicalComplex C c) (i : S → I) :
    (∀ s : S, ((F.mapHomologicalComplex c).obj (A.obj s)).ExactAt (i s)) ↔
      ∀ s : S, (A.obj s).ExactAt (i s) :=
  forall_congr' (fun s =>
    exactAt_map_iff_of_faithful_preservesHomology F (A.obj s) (i s))

/-- **Arbitrary family acyclicity detected by a faithful exact functor.**

For \(A:S\to\mathrm{Complex}_c(C)\),
\((\forall s,\ F_cA_s\text{ acyclic})\iff(\forall s,\ A_s\text{ acyclic})\).

Source: derived here.
-/
theorem family_acyclic_iff (A : S ⥤ HomologicalComplex C c) :
    (∀ s : S, ((F.mapHomologicalComplex c).obj (A.obj s)).Acyclic) ↔
      ∀ s : S, (A.obj s).Acyclic :=
  forall_congr' (fun s =>
    acyclic_map_iff_of_faithful_preservesHomology F (A.obj s))

/-- **Actual diagram transformations detected degreewise.**

For an original transformation \(\theta:A\to B\) and \(i:S\to I\),
\((\forall s,\ F_c(\theta_s)\in\mathrm{QI}_{i(s)})
 \iff(\forall s,\ \theta_s\in\mathrm{QI}_{i(s)})\).

Source: derived here.
-/
theorem family_quasiIsoAt_iff
    {A B : S ⥤ HomologicalComplex C c} (θ : A ⟶ B) (i : S → I) :
    (∀ s : S, QuasiIsoAt ((F.mapHomologicalComplex c).map (θ.app s)) (i s)) ↔
      ∀ s : S, QuasiIsoAt (θ.app s) (i s) :=
  forall_congr' (fun s =>
    quasiIsoAt_map_iff_of_faithful_preservesHomology F (θ.app s) (i s))

/-- **Actual component quasi-isomorphisms of arbitrary diagrams.**

For an original \(\theta:A\to B\),
\((\forall s,\ F_c(\theta_s)\in\mathrm{QI})
 \iff(\forall s,\ \theta_s\in\mathrm{QI})\).

Source: derived here.
-/
theorem family_quasiIso_iff
    {A B : S ⥤ HomologicalComplex C c} (θ : A ⟶ B) :
    (∀ s : S, QuasiIso ((F.mapHomologicalComplex c).map (θ.app s))) ↔
      ∀ s : S, QuasiIso (θ.app s) :=
  forall_congr' (fun s =>
    quasiIso_map_iff_of_faithful_preservesHomology F (θ.app s))

/-- **Reindexed family homology with independent degrees.**

For \(u:T\to S\), \(A:S\to\mathrm{Complex}_c(C)\), and \(i:T\to I\),
\((\forall t,\ H_{i(t)}(F_cA_{u(t)})=0)
 \iff(\forall t,\ H_{i(t)}A_{u(t)}=0)\).

Source: derived here.
-/
theorem reindex_family_homology_isZero_iff
    (u : T ⥤ S) (A : S ⥤ HomologicalComplex C c) (i : T → I) :
    (∀ t : T, IsZero (((F.mapHomologicalComplex c).obj
      (A.obj (u.obj t))).homology (i t))) ↔
        ∀ t : T, IsZero ((A.obj (u.obj t)).homology (i t)) := by
  simpa only [Functor.comp_obj] using family_homology_isZero_iff F (u ⋙ A) i

/-- **Reindexed original diagram transformations retain quasi-isomorphisms.**

For \(u:T\to S\) and an original \(\theta:A\to B\),
\((\forall t,\ F_c(\theta_{u(t)})\in\mathrm{QI})
 \iff(\forall t,\ \theta_{u(t)}\in\mathrm{QI})\).

Source: derived here.
-/
theorem reindex_family_quasiIso_iff
    (u : T ⥤ S) {A B : S ⥤ HomologicalComplex C c} (θ : A ⟶ B) :
    (∀ t : T, QuasiIso ((F.mapHomologicalComplex c).map (θ.app (u.obj t)))) ↔
      ∀ t : T, QuasiIso (θ.app (u.obj t)) := by
  simpa only [whiskerLeft_app] using family_quasiIso_iff F (whiskerLeft u θ)

/-- **Original arrows from a map between reindexing functors.**

For \(\alpha:u\to v\) and \(A:S\to\mathrm{Complex}_c(C)\),
\((\forall t,\ F_c(A(\alpha_t))\in\mathrm{QI})
 \iff(\forall t,\ A(\alpha_t)\in\mathrm{QI})\).

Source: derived here.
-/
theorem reindex_transformation_quasiIso_iff
    {u v : T ⥤ S} (α : u ⟶ v) (A : S ⥤ HomologicalComplex C c) :
    (∀ t : T, QuasiIso ((F.mapHomologicalComplex c).map (A.map (α.app t)))) ↔
      ∀ t : T, QuasiIso (A.map (α.app t)) := by
  simpa only [whiskerRight_app] using family_quasiIso_iff F (whiskerRight α A)

end HomologicalComplex
