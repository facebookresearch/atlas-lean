/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SelectedDualDerivedCharts
public import MathlibExt.CategoryTheory.Abelian.Injective.CoefficientDiagrams

/-!
# **Ordinary op duality for diagrams of additive coefficients**

Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions
in $C^{\mathrm{op}}$. The coefficient category $C\mathbin{\to^+}D$ consists of
additive functors and their natural transformations. The functor
$\mathcal L^n(F)=(L_nF^{\mathrm{op}})^{\mathrm{unop}}$ maps $\tau:F\to G$ to
$(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}$. The two reversals retain the original
coefficient order. The existing canonical right-derived op isomorphisms form a
natural isomorphism from the ordinary right-derived coefficient functor to
$\mathcal L^n$.

For a selected injective family $P$, write $\mathcal U_P^n(F)$ for the whole unop
homology reader of its actual dual family. The unop homology-op and left-derived
charts are natural on the coefficient category and therefore on every actual
coefficient diagram $A:J\to(C\mathbin{\to^+}D)$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD uJ vJ

namespace CategoryTheory.InjectiveResolution.Selected.Dual

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (P : ∀ X : C, InjectiveResolution X)

/-- **Unop left-derived coefficient functor.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 For $n\in\mathbb N$, additive
$F:C\to D$ maps to $(L_nF^{\mathrm{op}})^{\mathrm{unop}}$. A coefficient map
$\tau:F\to G$ maps to $(L_n\tau^{\mathrm{op}})^{\mathrm{unop}}$ with its original
source, target and composite order.

Source: derived here. -/
def unopLeftDerivedCoefficientFunctor (n : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := (F.obj.op.leftDerived n).unop
  map τ := (NatTrans.leftDerived ((AdditiveFunctor.forget C D).map τ).op n).unop
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id, NatTrans.op_id,
      NatTrans.leftDerived_id, NatTrans.unop_id]
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp, NatTrans.op_comp,
      NatTrans.leftDerived_comp, NatTrans.unop_comp]

/-- **Natural ordinary coefficient duality.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 The already-existing canonical
op isomorphisms give $\mathcal R^n\cong\mathcal L^n$ on the category of additive
coefficients, where $\mathcal R^n(F)=R^nF$.

Source: derived here. -/
def ordinaryOpCoefficientIso (n : ℕ) :
    Selected.nativeRightDerivedCoefficientFunctor (C := C) (D := D) n ≅
      unopLeftDerivedCoefficientFunctor (C := C) (D := D) n :=
  NatIso.ofComponents (fun F => F.obj.rightDerivedOpIso n) (by
    intro F G τ
    exact rightDerivedOpIso_coefficient ((AdditiveFunctor.forget C D).map τ) n)

/-- **Original canonical coefficient component.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 For every additive $F$ and
$X\in C$, the whole coefficient isomorphism retains the existing component
$R^nF(X)\cong(L_nF^{\mathrm{op}})^{\mathrm{unop}}(X)$.

Source: derived here. -/
@[simp]
theorem ordinaryOpCoefficientIso_hom_app (n : ℕ) (F : C ⥤+ D) (X : C) :
    ((ordinaryOpCoefficientIso (C := C) (D := D) n).hom.app F).app X =
      (F.obj.rightDerivedOpIsoApp n X).hom := rfl

/-- **Actual dual-family coefficient functor.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 The original dual coefficient
homology maps make $F\mapsto\mathcal U_{P,F}^n$ a functor on additive coefficients.

Source: derived here. -/
def dualCohomologyCoefficientFunctor (n : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := dualCohomologyModels P F.obj n
  map τ := dualCohomologyCoefficient P ((AdditiveFunctor.forget C D).map τ) n
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact dualCohomologyCoefficient_id P n
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact dualCohomologyCoefficient_comp P _ _ n

/-- **Whole selected homology-op coefficient chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 The actual native
homology-op charts form an isomorphism
$(F\mapsto\mathcal H_{P,F}^n)\cong(F\mapsto\mathcal U_{P,F}^n)$.

Source: derived here. -/
def dualHomologyCoefficientIso (n : ℕ) :
    Selected.cohomologyCoefficientFunctor (D := D) P n ≅ dualCohomologyCoefficientFunctor P n :=
  NatIso.ofComponents (fun F => dualCohomologyIso P F.obj n) (by
    intro F G τ
    exact dualCohomologyIso_coefficient P ((AdditiveFunctor.forget C D).map τ) n)

/-- **Whole selected left-derived coefficient chart.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 The actual projective
dual computation charts form
$(F\mapsto\mathcal U_{P,F}^n)\cong\mathcal L^n$ on additive coefficients.

Source: derived here. -/
def dualLeftDerivedCoefficientIso (n : ℕ) :
    dualCohomologyCoefficientFunctor P n ≅
      unopLeftDerivedCoefficientFunctor (C := C) (D := D) n :=
  NatIso.ofComponents (fun F => dualLeftDerivedIso P F.obj n) (by
    intro F G τ
    exact dualLeftDerivedIso_coefficient P ((AdditiveFunctor.forget C D).map τ) n)

/-- **Three coefficient charts equal ordinary op duality.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 For the original
selected family $P$, its ordinary right-derived, unop homology-op and unop
left-derived coefficient charts compose to the existing canonical duality.

Source: derived here. -/
theorem threeCoefficientCharts_eq (n : ℕ) :
    Selected.nativeCoefficientFamilyIso (D := D) P n ≪≫ dualHomologyCoefficientIso P n ≪≫
        dualLeftDerivedCoefficientIso P n = ordinaryOpCoefficientIso (C := C) (D := D) n := by
  apply Iso.ext
  apply NatTrans.ext
  intro F
  exact congrArg Iso.hom (threeCharts_eq_rightDerivedOpIso P F.obj n)

variable {J : Type uJ} [Category.{vJ} J]

/-- **Ordinary op duality on an actual coefficient diagram.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 For
$A:J\to(C\mathbin{\to^+}D)$, the actual canonical components give a natural
isomorphism between the ordinary right-derived and unop left-derived diagrams.

Source: derived here. -/
def opCoefficientDiagramIso (A : J ⥤ (C ⥤+ D)) (n : ℕ) :
    A ⋙ Selected.nativeRightDerivedCoefficientFunctor (C := C) (D := D) n ≅
      A ⋙ unopLeftDerivedCoefficientFunctor (C := C) (D := D) n :=
  Functor.isoWhiskerLeft A (ordinaryOpCoefficientIso (C := C) (D := D) n)

/-- **Original coefficient diagram square.**
Let $C,D$ be abelian, with injective resolutions in $C$ and projective resolutions in
$C^{\mathrm{op}}$. The category $C\mathbin{\to^+}D$ consists of additive functors and their
natural transformations; $P$ is an actual injective family.

 For $a:i\to j$ in the actual
diagram $A$ and $X\in C$, the native coefficient maps on $A(a)$ retain the
canonical right-derived op isomorphisms of $A(i)$ and $A(j)$.

Source: derived here. -/
@[reassoc]
theorem opCoefficientDiagramIso_naturality (A : J ⥤ (C ⥤+ D)) (n : ℕ)
    {i j : J} (a : i ⟶ j) (X : C) :
    ((A ⋙ Selected.nativeRightDerivedCoefficientFunctor (C := C) (D := D) n).map a).app X ≫
        ((opCoefficientDiagramIso A n).hom.app j).app X =
      ((opCoefficientDiagramIso A n).hom.app i).app X ≫
        ((A ⋙ unopLeftDerivedCoefficientFunctor (C := C) (D := D) n).map a).app X :=
  congrArg (fun t => t.app X) ((opCoefficientDiagramIso A n).hom.naturality a)

end CategoryTheory.InjectiveResolution.Selected.Dual
