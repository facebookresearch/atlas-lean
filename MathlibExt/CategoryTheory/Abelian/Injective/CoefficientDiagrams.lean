/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.NativeRightDerivedModels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# **Coefficient diagrams of right-derived models**

The category of additive functors carries both $F\mapsto R^nF$ and
$F\mapsto H^n(FP)$. Their computation isomorphisms form one natural
isomorphism over this entire coefficient category. Changing the chosen
injective family and restricting to a coefficient diagram preserve the
original source-object and coefficient-morphism squares.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD uJ vJ

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P Q : ∀ X : C, InjectiveResolution X)

/-- **Cohomology coefficient functor.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$F\mapsto H^n(FP)$.

Source: derived here. -/
def cohomologyCoefficientFunctor (n : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := cohomologyModels P F.obj n
  map τ := cohomologyCoefficientMap P ((AdditiveFunctor.forget C D).map τ) n
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact cohomologyCoefficientMap_id P n
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact cohomologyCoefficientMap_comp P _ _ n

/-- **Right derived coefficient functor.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$F\mapsto R^nF$.

Source: derived here. -/
def nativeRightDerivedCoefficientFunctor (n : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := F.obj.rightDerived n
  map τ := NatTrans.rightDerived ((AdditiveFunctor.forget C D).map τ) n
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact NatTrans.rightDerived_id F.obj n
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact NatTrans.rightDerived_comp _ _ n

/-- **Coefficient family iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$(F\mapsto R^nF)\cong(F\mapsto H^n(FP))$.

Source: derived here. -/
def nativeCoefficientFamilyIso (n : ℕ) :
    nativeRightDerivedCoefficientFunctor (C := C) (D := D) n ≅
      cohomologyCoefficientFunctor (D := D) P n :=
  NatIso.ofComponents (fun F => nativeDerivedIso P F.obj n) (by
    intro F G τ
    exact nativeDerivedIso_coefficient P ((AdditiveFunctor.forget C D).map τ) n)

/-- **Coefficient family iso hom app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$c_{P,F,X}^n:R^nF(X)\cong H^n(FP_X)$.

Source: derived here. -/
@[simp]
theorem nativeCoefficientFamilyIso_hom_app (n : ℕ) (F : C ⥤+ D) (X : C) :
    ((nativeCoefficientFamilyIso (D := D) P n).hom.app F).app X =
      ((P X).isoRightDerivedObj F.obj n).hom := rfl

/-- **Right derived coefficient functor map app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$\tau\mapsto R^n\tau$.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedCoefficientFunctor_map_app (n : ℕ) {F G : C ⥤+ D}
    (τ : F ⟶ G) (X : C) :
    ((nativeRightDerivedCoefficientFunctor n).map τ).app X =
      (NatTrans.rightDerived ((AdditiveFunctor.forget C D).map τ) n).app X := rfl

/-- **Cohomology coefficient functor map app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$\tau\mapsto H^n(\tau(P_X))$.

Source: derived here. -/
@[simp]
theorem cohomologyCoefficientFunctor_map_app (n : ℕ) {F G : C ⥤+ D}
    (τ : F ⟶ G) (X : C) :
    ((cohomologyCoefficientFunctor P n).map τ).app X = HomologicalComplex.homologyMap
      ((((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex
        (ComplexShape.up ℕ)).app (P X).cocomplex) n := rfl

/-- **Coefficient family iso naturality.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$c_{P,G}^nR^n\tau=H^n(\tau_P)c_{P,F}^n$.

Source: derived here. -/
@[reassoc]
theorem nativeCoefficientFamilyIso_naturality (n : ℕ) {F G : C ⥤+ D} (τ : F ⟶ G) :
    (nativeRightDerivedCoefficientFunctor n).map τ ≫
        (nativeCoefficientFamilyIso P n).hom.app G =
      (nativeCoefficientFamilyIso P n).hom.app F ≫
        (cohomologyCoefficientFunctor P n).map τ :=
  (nativeCoefficientFamilyIso P n).hom.naturality τ

/-- **Cohomology coefficient family comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$(F\mapsto H^n(FP))\cong(F\mapsto H^n(FQ))$.

Source: derived here. -/
def cohomologyCoefficientFamilyComparison (n : ℕ) :
    cohomologyCoefficientFunctor (D := D) P n ≅ cohomologyCoefficientFunctor Q n :=
  NatIso.ofComponents (fun F => cohomologyComparison P Q F.obj n) (by
    intro F G τ
    apply NatTrans.ext
    intro X
    exact cohomologyComparison_coefficient P Q ((AdditiveFunctor.forget C D).map τ) n X)

/-- **Cohomology coefficient family comparison app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$F\mapsto\theta_{P,Q,F}^n$.

Source: derived here. -/
@[simp]
theorem cohomologyCoefficientFamilyComparison_app (n : ℕ) (F : C ⥤+ D) :
    (cohomologyCoefficientFamilyComparison P Q n).app F =
      cohomologyComparison P Q F.obj n := rfl

/-- **Coefficient family iso comparison.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$\theta_{P,Q,F}^n c_{P,F}^n=c_{Q,F}^n$.

Source: derived here. -/
theorem nativeCoefficientFamilyIso_comparison (n : ℕ) :
    (nativeCoefficientFamilyIso (D := D) P n).hom ≫
        (cohomologyCoefficientFamilyComparison P Q n).hom =
      (nativeCoefficientFamilyIso Q n).hom := by
  apply NatTrans.ext
  intro F
  exact nativeDerivedIso_comparison P Q F.obj n

variable {J : Type uJ} [Category.{vJ} J]

/-- **Coefficient diagram iso.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$(R^n{-})\circ A\cong(H^n({-}P))\circ A$.

Source: derived here. -/
def coefficientDiagramIso (A : J ⥤ (C ⥤+ D)) (n : ℕ) :
    A ⋙ nativeRightDerivedCoefficientFunctor n ≅ A ⋙ cohomologyCoefficientFunctor P n :=
  Functor.isoWhiskerLeft A (nativeCoefficientFamilyIso P n)

/-- **Coefficient diagram iso app.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$j\mapsto c_{P,A_j}^n$.

Source: derived here. -/
@[simp]
theorem coefficientDiagramIso_app (A : J ⥤ (C ⥤+ D)) (n : ℕ) (j : J) :
    (coefficientDiagramIso P A n).app j = nativeDerivedIso P (A.obj j).obj n := rfl

/-- **Coefficient diagram iso naturality.**
Let $C,D$ be abelian with injective resolutions in $C$, $P,Q$ chosen families and $n\in\mathbb N$.
Let $A:J\to(C\mathbin{\to^+}D)$ be a coefficient diagram.

$c_{P,A_j}^nR^n(Af)=H^n((Af)_P)c_{P,A_i}^n$.

Source: derived here. -/
@[reassoc]
theorem coefficientDiagramIso_naturality (A : J ⥤ (C ⥤+ D)) (n : ℕ) {i j : J}
    (f : i ⟶ j) :
    (nativeRightDerivedCoefficientFunctor n).map (A.map f) ≫
        (coefficientDiagramIso P A n).hom.app j =
      (coefficientDiagramIso P A n).hom.app i ≫
        (cohomologyCoefficientFunctor P n).map (A.map f) :=
  (nativeCoefficientFamilyIso P n).hom.naturality (A.map f)

end CategoryTheory.InjectiveResolution.Selected
