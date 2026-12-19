/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Homology support and acyclic objects for exact right-derived functors

The original exact-functor homology comparison preserves both lower and
upper homology support. Faithfulness reflects them. The native derived
homology functors detect zero objects, giving an object-level acyclicity
criterion for the original bounded-below complex. It does not assert that
homology detects every individual derived morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD uS vS

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- **Native lower homology support.**

For abelian \(C\) with a fixed bounded-below derived category, let \(K\in D^+(C)\) and \(n\in\mathbb
Z\). Write \(H^iK\) for its native derived homology.

\[
K\in D^{\ge n}(C)\Longleftrightarrow H^iK=0\ \text{for all }i<n.
\]

Source: derived here.
-/
theorem isGE_iff_homology (K : DerivedCategory.Plus C) (n : ℤ) :
    K.IsGE n ↔ ∀ i : ℤ, i < n → IsZero ((homologyFunctor C i).obj K) := by
  exact (isGE_ι_obj_iff K n).symm.trans (DerivedCategory.isGE_iff (ι.obj K) n)

/-- **Native upper homology support.**

For abelian \(C\) with a fixed bounded-below derived category, let \(K\in D^+(C)\) and \(n\in\mathbb
Z\). Write \(H^iK\) for its native derived homology.

\[
K\in D^{\le n}(C)\Longleftrightarrow H^iK=0\ \text{for all }i>n.
\]

Source: derived here.
-/
theorem isLE_iff_homology (K : DerivedCategory.Plus C) (n : ℤ) :
    K.IsLE n ↔ ∀ i : ℤ, n < i → IsZero ((homologyFunctor C i).obj K) := by
  exact (isLE_ι_obj_iff K n).symm.trans (DerivedCategory.isLE_iff (ι.obj K) n)

/-- **Homology detection of zero objects.**

For abelian \(C\) with a fixed bounded-below derived category, let \(K\in D^+(C)\) and \(n\in\mathbb
Z\). Write \(H^iK\) for its native derived homology.

\[
[\forall i\in\mathbb Z,\ H^iK=0]\Longrightarrow K=0.
\]

Zero denotes a zero object; this is an object criterion, not detection of every morphism.

Source: derived here.
-/
theorem isZero_of_all_homology_isZero (K : DerivedCategory.Plus C)
    (h : ∀ n : ℤ, IsZero ((homologyFunctor C n).obj K)) : IsZero K := by
  let f : K ⟶ 0 := 0
  haveI : IsIso f := (DerivedCategory.Plus.isIso_iff f).mpr (fun n => by
    exact (h n).isIso
      (Functor.map_isZero (homologyFunctor C n) (isZero_zero _)) _)
  exact (isZero_zero _).of_iso (asIso f)

/-- **Native object acyclicity criterion.**

For abelian \(C\) with a fixed bounded-below derived category, let \(K\in D^+(C)\) and \(n\in\mathbb
Z\). Write \(H^iK\) for its native derived homology.

\[
K=0\Longleftrightarrow\forall i\in\mathbb Z,\ H^iK=0.
\]

This characterizes zero objects, not zero individual derived morphisms.

Source: derived here.
-/
theorem isZero_iff_all_homology_isZero (K : DerivedCategory.Plus C) :
    IsZero K ↔ ∀ n : ℤ, IsZero ((homologyFunctor C n).obj K) := by
  exact ⟨fun h n => Functor.map_isZero (homologyFunctor C n) h,
    isZero_of_all_homology_isZero K⟩

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Exact lower-support preservation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
[H^iA=0\ (i<n)]\Longrightarrow RF(Q_CA)\in D^{\ge n}(D).
\]

Let \(A\in\mathrm{Ch}^+(C)\) and \(n\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isGE
    (A : CochainComplex.Plus C) (n : ℤ) [A.obj.IsGE n] :
    (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)).IsGE n := by
  apply (DerivedCategory.Plus.isGE_iff_homology _ n).mpr
  intro i hi
  exact isZero_rightDerivedFunctorPlus_homology_of_preservesHomology F A i
    (A.obj.exactAt_of_isGE n i hi).isZero_homology

/-- **Exact upper-support preservation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
[H^iA=0\ (i>n)]\Longrightarrow RF(Q_CA)\in D^{\le n}(D).
\]

Let \(A\in\mathrm{Ch}^+(C)\) and \(n\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isLE
    (A : CochainComplex.Plus C) (n : ℤ) [A.obj.IsLE n] :
    (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)).IsLE n := by
  apply (DerivedCategory.Plus.isLE_iff_homology _ n).mpr
  intro i hi
  exact isZero_rightDerivedFunctorPlus_homology_of_preservesHomology F A i
    (A.obj.exactAt_of_isLE n i hi).isZero_homology

/-- **Faithful lower-support reflection.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_CA)\in D^{\ge n}(D)\Longleftrightarrow H^iA=0\ (i<n).
\]

Assume \(F\) faithful, \(A\in\mathrm{Ch}^+(C)\), and \(n\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isGE_iff_of_faithful
    [F.Faithful] (A : CochainComplex.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)).IsGE n ↔
      A.obj.IsGE n := by
  constructor
  · intro h
    rw [CochainComplex.isGE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (isZero_rightDerivedFunctorPlus_homology_iff_of_faithful F A i).mp
      ((DerivedCategory.Plus.isGE_iff_homology _ n).mp h i hi)
  · intro h
    letI : A.obj.IsGE n := h
    exact rightDerivedFunctorPlusExact_isGE F A n

/-- **Faithful upper-support reflection.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_CA)\in D^{\le n}(D)\Longleftrightarrow H^iA=0\ (i>n).
\]

Assume \(F\) faithful, \(A\in\mathrm{Ch}^+(C)\), and \(n\in\mathbb Z\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isLE_iff_of_faithful
    [F.Faithful] (A : CochainComplex.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)).IsLE n ↔
      A.obj.IsLE n := by
  constructor
  · intro h
    rw [CochainComplex.isLE_iff]
    intro i hi
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (isZero_rightDerivedFunctorPlus_homology_iff_of_faithful F A i).mp
      ((DerivedCategory.Plus.isLE_iff_homology _ n).mp h i hi)
  · intro h
    letI : A.obj.IsLE n := h
    exact rightDerivedFunctorPlusExact_isLE F A n

/-- **Exact acyclic-object preservation.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
[\forall n\in\mathbb Z,\ H^nA=0]\Longrightarrow RF(Q_CA)=0.
\]

Let \(A\in\mathrm{Ch}^+(C)\); zero denotes a zero object.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isZero_of_acyclic
    (A : CochainComplex.Plus C) (h : ∀ n : ℤ, IsZero (A.obj.homology n)) :
    IsZero (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)) := by
  apply DerivedCategory.Plus.isZero_of_all_homology_isZero
  exact fun n =>
    isZero_rightDerivedFunctorPlus_homology_of_preservesHomology F A n (h n)

/-- **Faithful exact object acyclicity.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
RF(Q_CA)=0\Longleftrightarrow\forall n\in\mathbb Z,\ H^nA=0.
\]

Assume \(F\) faithful and \(A\in\mathrm{Ch}^+(C)\). This is an object criterion.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isZero_iff_of_faithful
    [F.Faithful] (A : CochainComplex.Plus C) :
    IsZero (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj A)) ↔
      ∀ n : ℤ, IsZero (A.obj.homology n) := by
  rw [DerivedCategory.Plus.isZero_iff_all_homology_isZero]
  exact forall_congr (fun n =>
    isZero_rightDerivedFunctorPlus_homology_iff_of_faithful F A n)

/-- **Pointwise family object acyclicity.**

Let \(C,D\) be abelian with enough injectives in \(C\) and fixed bounded-below derived categories.
All
functors shown are additive and preserve homology. Write \(F_*\) for the termwise cochain functor,
\(Q_C,Q_D\) for localization, \(RF=R^+F\), and \(\mu_F(A)=\eta_F(A)^{-1}:RF(Q_CA)\simeq
Q_D(F_*A)\) for the native unit inverse.

\[
[\forall s,\ RF(Q_C\mathcal A(s))=0]\Longleftrightarrow[\forall s,n,\ H^n\mathcal A(s)=0].
\]

Assume \(F\) faithful and \(\mathcal A:S\to\mathrm{Ch}^+(C)\). Individual lower bounds may vary
with \(s\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_family_isZero_iff
    [F.Faithful] {S : Type uS} [Category.{vS} S] (A : S ⥤ CochainComplex.Plus C) :
    (∀ s : S, IsZero (F.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (A.obj s)))) ↔
      ∀ (s : S) (n : ℤ), IsZero ((A.obj s).obj.homology n) := by
  exact forall_congr (fun s => rightDerivedFunctorPlusExact_isZero_iff_of_faithful F (A.obj s))

end CategoryTheory.Functor
