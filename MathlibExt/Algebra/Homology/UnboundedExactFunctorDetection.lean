/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ComplexHomologyFunctorComparison
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Faithful exact functors detect ordinary unbounded homology

All complexes in this file are ordinary homological complexes of an arbitrary
shape. Native homology comparisons detect exactness, acyclicity and actual
quasi-isomorphisms. No boundedness, injective replacement or derived category
is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.Faithful]

/-- **Faithful exact detection of ordinary exactness.**

For abelian \(C,D\), faithful additive homology-preserving \(F:C\to D\), and
any ordinary \(c\)-complex \(K\), the degree \(i\) criterion is
\(F_c(K)\text{ exact at }i\iff K\text{ exact at }i\).

Source: derived here.
-/
theorem exactAt_map_iff_of_faithful_preservesHomology
    (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).ExactAt i ↔ K.ExactAt i := by
  rw [exactAt_iff_isZero_homology, exactAt_iff_isZero_homology]
  exact CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i K

/-- **Faithful exact detection of an ordinary acyclic complex.**

For the same \(F\), every possibly unbounded \(K\) satisfies
\(F_c(K)\text{ acyclic}\iff K\text{ acyclic}\).

Source: derived here.
-/
theorem acyclic_map_iff_of_faithful_preservesHomology
    (K : HomologicalComplex C c) :
    ((F.mapHomologicalComplex c).obj K).Acyclic ↔ K.Acyclic := by
  rw [acyclic_iff, acyclic_iff]
  exact forall_congr' (fun i =>
    exactAt_map_iff_of_faithful_preservesHomology F K i)

/-- **Faithful exact detection of an ordinary quasi-isomorphism in one degree.**

For an actual \(f:K\to L\) of arbitrary \(c\)-complexes,
\(F_c(f)\in\mathrm{QI}_i\iff f\in\mathrm{QI}_i\).

Source: derived here.
-/
theorem quasiIsoAt_map_iff_of_faithful_preservesHomology
    {K L : HomologicalComplex C c} (f : K ⟶ L) (i : I) :
    QuasiIsoAt ((F.mapHomologicalComplex c).map f) i ↔ QuasiIsoAt f i := by
  letI : F.ReflectsIsomorphisms := inferInstance
  exact quasiIsoAt_map_iff_of_preservesHomology f F i

/-- **Faithful exact detection of every ordinary quasi-isomorphism.**

For an actual \(f:K\to L\) of arbitrary, possibly unbounded complexes,
\(F_c(f)\in\mathrm{QI}\iff f\in\mathrm{QI}\).

Source: derived here.
-/
theorem quasiIso_map_iff_of_faithful_preservesHomology
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    QuasiIso ((F.mapHomologicalComplex c).map f) ↔ QuasiIso f := by
  letI : F.ReflectsIsomorphisms := inferInstance
  exact quasiIso_map_iff_of_preservesHomology f F

/-- **Vanishing of mapped ordinary homology in an arbitrary degree set.**

For \(S\subseteq I\), faithful exact \(F\) detects
\((\forall i\in S,\ H_i(F_cK)=0)\iff(\forall i\in S,\ H_iK=0)\).

Source: derived here.
-/
theorem homology_isZero_on_map_iff
    (K : HomologicalComplex C c) (S : Set I) :
    (∀ i ∈ S, IsZero (((F.mapHomologicalComplex c).obj K).homology i)) ↔
      ∀ i ∈ S, IsZero (K.homology i) := by
  exact forall_congr' (fun i => forall_congr' (fun _ =>
    CategoryTheory.Functor.isZero_complex_homology_map_iff_of_faithful F c i K))

/-- **Exactness in an arbitrary set of degrees.**

For \(S\subseteq I\), the ordinary complex satisfies
\((\forall i\in S,\ F_cK\text{ exact at }i)
 \iff(\forall i\in S,\ K\text{ exact at }i)\).

Source: derived here.
-/
theorem exactAt_on_map_iff
    (K : HomologicalComplex C c) (S : Set I) :
    (∀ i ∈ S, ((F.mapHomologicalComplex c).obj K).ExactAt i) ↔
      ∀ i ∈ S, K.ExactAt i :=
  forall_congr' (fun i => forall_congr' (fun _ =>
    exactAt_map_iff_of_faithful_preservesHomology F K i))

/-- **Actual quasi-isomorphisms in a selected set of degrees.**

For an original \(f:K\to L\) and \(S\subseteq I\),
\((\forall i\in S,\ F_c(f)\in\mathrm{QI}_i)
 \iff(\forall i\in S,\ f\in\mathrm{QI}_i)\).

Source: derived here.
-/
theorem quasiIsoAt_on_map_iff
    {K L : HomologicalComplex C c} (f : K ⟶ L) (S : Set I) :
    (∀ i ∈ S, QuasiIsoAt ((F.mapHomologicalComplex c).map f) i) ↔
      ∀ i ∈ S, QuasiIsoAt f i :=
  forall_congr' (fun i => forall_congr' (fun _ =>
    quasiIsoAt_map_iff_of_faithful_preservesHomology F f i))

end HomologicalComplex
