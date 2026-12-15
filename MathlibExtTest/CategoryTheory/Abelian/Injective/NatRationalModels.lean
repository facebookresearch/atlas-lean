/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.ZeroEdgeModels
public import MathlibExt.CategoryTheory.Abelian.Injective.FinitePaths
public import MathlibExt.CategoryTheory.Abelian.Injective.ModelRows
public import MathlibExt.CategoryTheory.Abelian.Injective.SourceIsomorphisms
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Tactic.NormNum

/-!
# **Rational injective models and coefficient universes**

Left inverses of injective linear maps extend every morphism into a
rational module, making that module injective. Its degree-zero resolution
gives concrete descents. The universe-lift functor retains
$U(f_2)(\uparrow3)=\uparrow6$ for multiplication $f_2$ by two; coefficient
transformations by two and three retain the same lifted rational values.
The degree-zero unit computes an ordinary right-derived source map, and
finite paths retain their repeated scalar values.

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
open CategoryTheory.InjectiveResolution.Selected

namespace MathlibExtTest.InjectiveNatRationalModels

abbrev C := ModuleCat.{0} ℚ
abbrev D := ModuleCat.{1} ℚ

/-- **Vector injective.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\operatorname{Hom}_{\mathbb Q}(-,M)\text{ extends across every monomorphism}$.

Source: derived here. -/
instance vectorInjective (M : C) : Injective M where
  factors g f := by
    have hker : LinearMap.ker f.hom = ⊥ :=
      LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp (inferInstance))
    refine ⟨ModuleCat.ofHom (g.hom.comp f.hom.leftInverse), ?_⟩
    apply ModuleCat.hom_ext
    change (g.hom.comp f.hom.leftInverse).comp f.hom = g.hom
    rw [LinearMap.comp_assoc, LinearMap.leftInverse_comp_of_inj hker, LinearMap.comp_id]

/-- **Self family.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$P_M=s(M)$.

Source: derived here. -/
def selfFamily (M : C) : InjectiveResolution M := InjectiveResolution.self M

instance nativeHasInjectiveResolutions : HasInjectiveResolutions C :=
  hasInjectiveResolutions selfFamily

/-- **Canonical family.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$Q_M\text{ is an injective resolution of }M$.

Source: derived here. -/
def canonicalFamily (M : C) : InjectiveResolution M := injectiveResolution M

abbrev X : C := ModuleCat.of ℚ ℚ
abbrev U : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℚ

def scale (r : ℚ) : X ⟶ X :=
  ModuleCat.ofHom (r • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))

/-- **Self map zero.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$m_P(f)^0=f$.

Source: derived here. -/
theorem selfMap_zero {M N : C} (f : M ⟶ N) :
    (cochainMap selfFamily f).f 0 = f := by
  have h := cochainMap_zero_augmentation selfFamily f
  change (𝟙 M) ≫ (cochainMap selfFamily f).f 0 = f ≫ (𝟙 N) at h
  simpa only [Category.id_comp, Category.comp_id] using! h

theorem originalTwo_value : (cochainMap selfFamily (scale 2)).f 0 (3 : ℚ) = (6 : ℚ) := by
  rw [selfMap_zero]
  change (2 : ℚ) * 3 = 6
  norm_num

/-- **Mapped two value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$U(m_P(f_2)^0)(\uparrow3)=\uparrow6$.

Source: derived here. -/
theorem mappedTwo_value :
    (((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (cochainMap selfFamily (scale 2))).f 0).hom (ULift.up (3 : ℚ)) =
        ULift.up (6 : ℚ) := by
  change (U.map ((cochainMap selfFamily (scale 2)).f 0)).hom (ULift.up (3 : ℚ)) =
    ULift.up (6 : ℚ)
  rw [selfMap_zero]
  apply ULift.ext
  change (2 : ℚ) * 3 = 6
  norm_num

def twoCoefficient : U ⟶ U := (2 : ℚ) • 𝟙 U
def threeCoefficient : U ⟶ U := (3 : ℚ) • 𝟙 U

theorem twoCoefficient_value :
    (twoCoefficient.app X).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ) := by
  apply ULift.ext
  change (2 : ℚ) * 3 = 6
  norm_num

theorem threeCoefficient_value :
    (threeCoefficient.app X).hom (ULift.up (2 : ℚ)) = ULift.up (6 : ℚ) := by
  apply ULift.ext
  change (3 : ℚ) * 2 = 6
  norm_num

/-- **Two coefficient ne id.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\tau_2\ne1_U$.

Source: derived here. -/
theorem twoCoefficient_ne_id : twoCoefficient ≠ 𝟙 U := by
  intro h
  have e := ConcreteCategory.congr_hom (congrArg (fun τ => τ.app X) h)
    (ULift.up (1 : ℚ))
  have e' := congrArg ULift.down e
  change (2 : ℚ) * 1 = 1 at e'
  norm_num at e'

/-- **Coefficient composite value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$(\tau_3\tau_2)_X(\uparrow1)=\uparrow6$.

Source: derived here. -/
theorem coefficientComposite_value :
    ((twoCoefficient ≫ threeCoefficient).app X).hom (ULift.up (1 : ℚ)) =
      ULift.up (6 : ℚ) := by
  apply ULift.ext
  change (3 : ℚ) * (2 * 1) = 6
  norm_num

/-- **Two model coefficient value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\tau_2(P_X)^0(\uparrow3)=\uparrow6$.

Source: derived here. -/
theorem twoModelCoefficient_value :
    (((twoCoefficient.mapHomologicalComplex (ComplexShape.up ℕ)).app
      (selfFamily X).cocomplex).f 0).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ) := by
  change (twoCoefficient.app X).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ)
  exact twoCoefficient_value

/-- **Finite path two value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$(m_P(f_2)m_P(f_2))^0(1)=4$.

Source: derived here. -/
theorem finitePathTwo_value :
    (cochainPath selfFamily (fun _ => X) (fun _ => scale 2) 2).f 0 (1 : ℚ) = (4 : ℚ) := by
  simp only [cochainPath, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.id_comp, selfMap_zero]
  change (2 : ℚ) * (2 * 1) = 4
  norm_num

/-- **Mapped finite path two value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$U((m_P(f_2)m_P(f_2))^0)(\uparrow1)=\uparrow4$.

Source: derived here. -/
theorem mappedFinitePathTwo_value :
    (((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (cochainPath selfFamily (fun _ => X) (fun _ => scale 2) 2)).f 0).hom
        (ULift.up (1 : ℚ)) = ULift.up (4 : ℚ) := by
  apply ULift.ext
  change (cochainPath selfFamily (fun _ => X) (fun _ => scale 2) 2).f 0 (1 : ℚ) = (4 : ℚ)
  exact finitePathTwo_value

/-- **Two family square.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\theta_X\mathcal M_P(f_2)=\mathcal M_Q(f_2)\theta_X$.

Source: derived here. -/
theorem twoFamily_square :
    (models selfFamily).map (scale 2) ≫ (comparison selfFamily canonicalFamily).hom.app X =
      (comparison selfFamily canonicalFamily).hom.app X ≫
        (models canonicalFamily).map (scale 2) :=
  (comparison selfFamily canonicalFamily).hom.naturality (scale 2)

/-- **Two derived square.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$c_{P,U,X}^n(R^n\tau_2)_X=H^n(\tau_2(P_X))c_{P,U,X}^n$.

Source: derived here. -/
theorem twoDerived_square (n : ℕ) :
    (NatTrans.rightDerived twoCoefficient n).app X ≫ (nativeDerivedIso selfFamily U n).hom.app X =
      (nativeDerivedIso selfFamily U n).hom.app X ≫
        (cohomologyCoefficientMap selfFamily twoCoefficient n).app X :=
  nativeDerivedIso_coefficient_app selfFamily twoCoefficient n X

/-- **Positive model is zero.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$H^{n+1}(UP_X)=0$.

Source: derived here. -/
theorem positive_model_isZero (n : ℕ) :
    IsZero ((cohomologyModels selfFamily U (n + 1)).obj X) :=
  cohomologyModels_isZero_injective_succ selfFamily U n X

/-- **Zero unit iso.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\eta_{U,X}:UX\cong R^0U(X)$.

Source: derived here. -/
def nativeZeroUnitIso : U.obj X ≅ (U.rightDerived 0).obj X :=
  asIso (U.toRightDerivedZero.app X)

/-- **Zero unit two map.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\eta_{U,X}^{-1}R^0U(f_2)\eta_{U,X}=U(f_2)$.

Source: derived here. -/
theorem nativeZeroUnit_two_map :
    nativeZeroUnitIso.hom ≫ (U.rightDerived 0).map (scale 2) ≫ nativeZeroUnitIso.inv =
      U.map (scale 2) := by
  change U.toRightDerivedZero.app X ≫ (U.rightDerived 0).map (scale 2) ≫
      nativeZeroUnitIso.inv = U.map (scale 2)
  rw [← Category.assoc, ← U.toRightDerivedZero.naturality (scale 2), Category.assoc,
    nativeZeroUnitIso.hom_inv_id, Category.comp_id]

/-- **Right derived two value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$\eta_{U,X}^{-1}R^0U(f_2)\eta_{U,X}(\uparrow3)=\uparrow6$.

Source: derived here. -/
theorem nativeRightDerivedTwo_value :
    nativeZeroUnitIso.inv.hom
      (((U.rightDerived 0).map (scale 2)).hom
        (nativeZeroUnitIso.hom.hom (ULift.up (3 : ℚ)))) = ULift.up (6 : ℚ) := by
  have h := ConcreteCategory.congr_hom nativeZeroUnit_two_map (ULift.up (3 : ℚ))
  change nativeZeroUnitIso.inv.hom
      (((U.rightDerived 0).map (scale 2)).hom
        (nativeZeroUnitIso.hom.hom (ULift.up (3 : ℚ)))) =
    (U.map (scale 2)).hom (ULift.up (3 : ℚ)) at h
  refine h.trans ?_
  apply ULift.ext
  change (2 : ℚ) * 3 = 6
  norm_num

/-- **Original singleton rows zero.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$d^{0,1}_{\mathcal M_P(sX)}=0$.

Source: derived here. -/
theorem originalSingleton_rows_zero :
    (modelRows selfFamily (ComplexShape.up ℕ) ((CochainComplex.single₀ C).obj X)).d 0 1 = 0 := by
  change (models selfFamily).map (((CochainComplex.single₀ C).obj X).d 0 1) = 0
  rw [HomologicalComplex.single_obj_d, Functor.map_zero]

/-- **Scale two iso.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$f_2^{-1}=f_{1/2}$.

Source: derived here. -/
def scaleTwoIso : X ≅ X where
  hom := scale 2
  inv := scale (1 / 2)
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (1 / 2 : ℚ) * (2 * x) = x
    rw [← mul_assoc]
    norm_num
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℚ) * ((1 / 2) * x) = x
    rw [← mul_assoc]
    norm_num

/-- **Source equivalence two value.**
In $C=\operatorname{ModuleCat}^{0}(\mathbb Q)$ and $D=\operatorname{ModuleCat}^{1}(\mathbb Q)$, let
$U$ be universe lift, $X=\mathbb Q$, $P_M=s(M)$ and $Q$ the canonical family.

$m_P(f_2)^0(3)=6$.

Source: derived here. -/
theorem sourceEquivalenceTwo_value :
    (sourceHomotopyEquiv selfFamily scaleTwoIso).hom.f 0 (3 : ℚ) = (6 : ℚ) :=
  originalTwo_value

example : Injective X := inferInstance
example : (cochainMap selfFamily (scale 2)).f 0 (3 : ℚ) = (6 : ℚ) := originalTwo_value
example : (((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (cochainMap selfFamily (scale 2))).f 0).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ) :=
  mappedTwo_value
example : (twoCoefficient.app X).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ) :=
  twoCoefficient_value
example : (threeCoefficient.app X).hom (ULift.up (2 : ℚ)) = ULift.up (6 : ℚ) :=
  threeCoefficient_value
example : twoCoefficient ≠ 𝟙 U := twoCoefficient_ne_id
example : ((twoCoefficient ≫ threeCoefficient).app X).hom (ULift.up (1 : ℚ)) =
    ULift.up (6 : ℚ) := coefficientComposite_value
example : (((twoCoefficient.mapHomologicalComplex (ComplexShape.up ℕ)).app
    (selfFamily X).cocomplex).f 0).hom (ULift.up (3 : ℚ)) = ULift.up (6 : ℚ) :=
  twoModelCoefficient_value
example : (cochainPath selfFamily (fun _ => X) (fun _ => scale 2) 2).f 0 (1 : ℚ) = (4 : ℚ) :=
  finitePathTwo_value
example : (((U.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (cochainPath selfFamily (fun _ => X) (fun _ => scale 2) 2)).f 0).hom (ULift.up (1 : ℚ)) =
      ULift.up (4 : ℚ) := mappedFinitePathTwo_value
example : (models selfFamily).map (scale 2) ≫ (comparison selfFamily canonicalFamily).hom.app X =
    (comparison selfFamily canonicalFamily).hom.app X ≫ (models canonicalFamily).map (scale 2) :=
  twoFamily_square
example (n : ℕ) : (NatTrans.rightDerived twoCoefficient n).app X ≫
    (nativeDerivedIso selfFamily U n).hom.app X = (nativeDerivedIso selfFamily U n).hom.app X ≫
      (cohomologyCoefficientMap selfFamily twoCoefficient n).app X := twoDerived_square n
example (n : ℕ) : IsZero ((cohomologyModels selfFamily U (n + 1)).obj X) :=
  positive_model_isZero n
example : nativeZeroUnitIso.inv.hom (((U.rightDerived 0).map (scale 2)).hom
    (nativeZeroUnitIso.hom.hom (ULift.up (3 : ℚ)))) = ULift.up (6 : ℚ) :=
  nativeRightDerivedTwo_value
example : (modelRows selfFamily (ComplexShape.up ℕ) ((CochainComplex.single₀ C).obj X)).d 0 1 = 0 :=
  originalSingleton_rows_zero
example : Nonempty (HomotopyEquiv (selfFamily X).cocomplex (selfFamily X).cocomplex) :=
  ⟨sourceHomotopyEquiv selfFamily scaleTwoIso⟩
example : (sourceHomotopyEquiv selfFamily scaleTwoIso).hom.f 0 (3 : ℚ) = (6 : ℚ) :=
  sourceEquivalenceTwo_value

end MathlibExtTest.InjectiveNatRationalModels
