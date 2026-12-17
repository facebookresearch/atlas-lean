/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NaturalCoefficientRecoveryConnectingRanges
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorIntegerRelations
public import MathlibExt.CategoryTheory.Abelian.Ext.MixedFunctorConnectingRectangles
public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Prod

/-!
# An actual exact doubling functor and all-degree mod-four coefficient recovery

On mod-four modules, the functor $F(X)=X\times X$ is additive and exact, but not full.
Its actual diagonal and first projection form a natural retract. The sum trace
has coefficient degree two, while twice the first projection plus the second
has degree three. The original positive Ext classes remain nonzero after $F$;
first-projection recovery detects them, the degree-two trace kills them, and
the degree-three trace recovers them.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MathlibExtTest.ModFourAllPositiveExt

namespace MathlibExtTest.ExactDoublingModFourCoefficient

/-- **The actual doubling functor on mod-four modules.**
Let $R=\mathbb Z/4$ and $C=\operatorname{ModuleCat}^{0}_R$.
Define $F:C\to C$ by $F(X)=X\times X$ and $F(f)(x,y)=(f(x),f(y))$,
using the native product-module structure and the actual linear map of $f$.

Source: derived here. -/
def doubling : C ⥤ C where
  obj X := ModuleCat.of R (X × X)
  map f := ModuleCat.ofHom (f.hom.prodMap f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    ext x : 1
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x : 1
    rfl

/-- **The actual doubling functor is additive.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, one has
$F(f+g)=F(f)+F(g)$ on the two original coordinates of every module morphism.

Source: derived here. -/
instance doubling_additive : doubling.Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    ext x : 1
    rfl

/-- **Doubling preserves the original exactness of each module sequence.**
For $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$ and $F(X)=X\times X$,
every exact short complex $S$ gives an exact short complex $F(S)$.
Each actual kernel element has a preimage in both coordinates by exactness of $S$.

Source: derived here. -/
lemma doubling_map_exact (S : ShortComplex C) (h : S.Exact) : (S.map doubling).Exact := by
  have hs := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  intro x
  change ((S.g x.1, S.g x.2) = (0, 0)) ↔
    ∃ y : S.X₁ × S.X₁, (S.f y.1, S.f y.2) = x
  constructor
  · intro hx
    have h₁ : S.g x.1 = 0 := congrArg Prod.fst hx
    have h₂ : S.g x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨y₁, hy₁⟩ := (hs x.1).mp h₁
    obtain ⟨y₂, hy₂⟩ := (hs x.2).mp h₂
    exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩
  · rintro ⟨y, rfl⟩
    exact Prod.ext ((hs (S.f y.1)).mpr ⟨y.1, rfl⟩)
      ((hs (S.f y.2)).mpr ⟨y.2, rfl⟩)

/-- **The original doubling functor preserves finite limits.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, the native exact-functor criterion
applied to the proved module-sequence exactness gives finite-limit preservation.

Source: derived here. -/
instance doubling_preservesFiniteLimits : PreservesFiniteLimits doubling := by
  have h := ((Functor.exact_tfae doubling).out 2 4).mp doubling_map_exact
  exact h.1

/-- **The original doubling functor preserves finite colimits.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, the same proved exactness criterion
gives finite-colimit preservation. This exactness is earned from actual coordinates.

Source: derived here. -/
instance doubling_preservesFiniteColimits : PreservesFiniteColimits doubling := by
  have h := ((Functor.exact_tfae doubling).out 2 4).mp doubling_map_exact
  exact h.2

/-- **The actual diagonal is a natural coefficient inclusion.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, define
$\iota:\mathrm{Id}_C\to F$ by $\iota_X(x)=(x,x)$.
Naturality retains the original module morphism in both coordinates.

Source: derived here. -/
def diagonal : 𝟭 C ⟶ doubling where
  app X := ModuleCat.ofHom ((LinearMap.id : X →ₗ[R] X).prod LinearMap.id)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x : 1
    rfl

/-- **The actual first projection is a natural coefficient retraction.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, define
$\pi_1:F\to\mathrm{Id}_C$ by $\pi_{1,X}(x,y)=x$.

Source: derived here. -/
def firstProjection : doubling ⟶ 𝟭 C where
  app X := ModuleCat.ofHom (LinearMap.fst R X X)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x : 1
    rfl

/-- **The original sum trace is a natural coefficient map.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, define
$t_2:F\to\mathrm{Id}_C$ by $t_{2,X}(x,y)=x+y$.
The module morphisms preserve this actual additive trace.

Source: derived here. -/
def sumTrace : doubling ⟶ 𝟭 C where
  app X := ModuleCat.ofHom (LinearMap.fst R X X + LinearMap.snd R X X)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x : 1
    exact (f.hom.map_add x.1 x.2).symm

/-- **The original weighted trace has coefficient degree three.**
For $R=\mathbb Z/4$ and $F(X)=X\times X$, define
$t_3:F\to\mathrm{Id}_C$ by $t_{3,X}(x,y)=2x+y$, using integer scalar action.
The original linear morphisms preserve this weighted additive trace.

Source: derived here. -/
def thirdTrace : doubling ⟶ 𝟭 C where
  app X := ModuleCat.ofHom ((2 : ℤ) • LinearMap.fst R X X + LinearMap.snd R X X)
  naturality := by
    intro X Y f
    apply ModuleCat.hom_ext
    ext x : 1
    change (2 : ℤ) • f.hom x.1 + f.hom x.2 = f.hom ((2 : ℤ) • x.1 + x.2)
    rw [map_add, map_zsmul]

/-- **The original diagonal and first projection form an actual natural retract.**
For $R=\mathbb Z/4$, $\iota_X(x)=(x,x)$ and $\pi_{1,X}(x,y)=x$ satisfy
$\iota;\pi_1=\mathrm{id}_{\mathrm{Id}_C}$ on every original module.

Source: derived here. -/
lemma diagonal_firstProjection : diagonal ≫ firstProjection = 𝟙 (𝟭 C) := by
  apply NatTrans.ext
  intro X
  apply ModuleCat.hom_ext
  ext x : 1
  rfl

/-- **The sum trace after the original diagonal is multiplication by two.**
For $R=\mathbb Z/4$, $\iota_X(x)=(x,x)$ and $t_{2,X}(x,y)=x+y$ satisfy
$\iota;t_2=2\,\mathrm{id}_{\mathrm{Id}_C}$ with the native integer action.

Source: derived here. -/
lemma diagonal_sumTrace : diagonal ≫ sumTrace = (2 : ℤ) • 𝟙 (𝟭 C) := by
  apply NatTrans.ext
  intro X
  apply ModuleCat.hom_ext
  ext x : 1
  change x + x = (2 : ℤ) • x
  simp only [two_zsmul]

/-- **The weighted trace after the original diagonal is multiplication by three.**
For $R=\mathbb Z/4$, $\iota_X(x)=(x,x)$ and $t_{3,X}(x,y)=2x+y$ satisfy
$\iota;t_3=3\,\mathrm{id}_{\mathrm{Id}_C}$ with the native integer action.

Source: derived here. -/
lemma diagonal_thirdTrace : diagonal ≫ thirdTrace = (3 : ℤ) • 𝟙 (𝟭 C) := by
  apply NatTrans.ext
  intro X
  apply ModuleCat.hom_ext
  ext x : 1
  change (2 : ℤ) • x + x = (3 : ℤ) • x
  rw [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, one_zsmul]

/-- **The actual exact doubling functor is not full.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with its quotient action and $F(X)=X\times X$.
The endomorphism $(x,y)\mapsto(x,0)$ of $F(M)$ cannot be $F(f)$ for any $f:M\to M$.
Thus the all-degree Ext detection below uses the proved natural retract, not fullness.

Source: derived here. -/
lemma doubling_not_full : ¬ doubling.Full := by
  intro hfull
  letI : doubling.Full := hfull
  let p : doubling.obj M ⟶ doubling.obj M :=
    ModuleCat.ofHom ((LinearMap.fst R M M).prod (0 : M × M →ₗ[R] M))
  let f : M ⟶ M := doubling.preimage p
  have hp : doubling.map f = p := doubling.map_preimage p
  have h₁ := congrArg (fun g => g.hom ((1 : M₀), (0 : M₀))) hp
  have h₂ := congrArg (fun g => g.hom ((0 : M₀), (1 : M₀))) hp
  change (f.hom (1 : M₀), f.hom 0) = ((1 : M₀), 0) at h₁
  change (f.hom (0 : M₀), f.hom 1) = ((0 : M₀), 0) at h₂
  exact one_ne_zero ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.snd h₂))

/-- **The original positive Ext family has an actual doubled image in every degree.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with its reduction action and
$S=(M\xrightarrow{1\mapsto2}R\xrightarrow{\rho}M)$. The existing family is
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. For $F(X)=X\times X$, define
$E_{n+1}=F_*e_{n+1}\in\operatorname{Ext}^{n+1}_R(FM,FM)$.

Source: derived here. -/
def doubledExtClass (n : ℕ) : Ext (doubling.obj M) (doubling.obj M) (n + 1) :=
  (higherExtClass n).mapExactFunctor doubling

/-- **The actual doubled Ext class is nonzero in every positive degree.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$, $S=(M\xrightarrow{1\mapsto2}R\to M)$
with its actual quotient map, and $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$.
For $F(X)=X\times X$, the actual $E_{n+1}=F_*e_{n+1}$ is nonzero for every
$n\in\mathbb N$, detected by the original diagonal and first projection.

Source: derived here. -/
lemma doubledExtClass_ne_zero (n : ℕ) : doubledExtClass n ≠ 0 := by
  intro hz
  apply higherExtClass_ne_zero n
  exact (Ext.mapExactFunctor_eq_zero_iff_of_natural_retract doubling diagonal firstProjection
    diagonal_firstProjection (higherExtClass n)).mp hz

/-- **First-projection recovery returns the actual original positive class.**
For the original $R=\mathbb Z/4$ self-extension of $M=\mathbb Z/2$, let
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ and $E_{n+1}=F_*e_{n+1}$ for $F(X)=X\times X$.
The actual recovery defined by $\iota_X(x)=(x,x)$, $\pi_{1,X}(x,y)=x$ satisfies
$q_1(E_{n+1})=e_{n+1}$ in $\operatorname{Ext}^{n+1}_R(M,M)$.

Source: derived here. -/
lemma first_recovery_doubledExtClass (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal firstProjection M M (n + 1)
      (doubledExtClass n) = higherExtClass n := by
  have h1 : diagonal ≫ firstProjection = (1 : ℤ) • 𝟙 (𝟭 C) := by
    simpa only [one_zsmul] using diagonal_firstProjection
  simpa only [doubledExtClass, one_zsmul] using
    Ext.naturalCoefficientRecovery_mapExactFunctor doubling diagonal firstProjection 1 h1
      (higherExtClass n)

/-- **The sum-trace recovery kills a nonzero actual class in every positive degree.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, the original self-extension family
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ and $E_{n+1}=F_*e_{n+1}$ with $F(X)=X\times X$,
the recovery from $\iota_X(x)=(x,x)$ and $t_{2,X}(x,y)=x+y$ satisfies
$q_2(E_{n+1})=2e_{n+1}=0$ for every $n\in\mathbb N$.

Source: derived here. -/
lemma sum_recovery_doubledExtClass (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal sumTrace M M (n + 1)
      (doubledExtClass n) = 0 := by
  rw [doubledExtClass,
    Ext.naturalCoefficientRecovery_mapExactFunctor doubling diagonal sumTrace 2 diagonal_sumTrace]
  exact two_ext_eq_zero (n + 1) (higherExtClass n)

/-- **The weighted trace recovers the nonzero actual class in every positive degree.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, the original family
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ and $E_{n+1}=F_*e_{n+1}$ with $F(X)=X\times X$,
the recovery from $\iota_X(x)=(x,x)$ and $t_{3,X}(x,y)=2x+y$ satisfies
$q_3(E_{n+1})=3e_{n+1}=e_{n+1}$.

Source: derived here. -/
lemma third_recovery_doubledExtClass (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal thirdTrace M M (n + 1)
      (doubledExtClass n) = higherExtClass n := by
  rw [doubledExtClass,
    Ext.naturalCoefficientRecovery_mapExactFunctor doubling diagonal thirdTrace 3
      diagonal_thirdTrace]
  exact three_ext_eq_self (n + 1) (higherExtClass n)

/-- **The actual degree-two trace recovery fails injectivity in every positive degree.**
For the original mod-four self-extension of $M=\mathbb Z/2$, let
$F(X)=X\times X$, $\iota_X(x)=(x,x)$ and $t_{2,X}(x,y)=x+y$.
The recovery $q_2:\operatorname{Ext}^{n+1}_R(FM,FM)\to\operatorname{Ext}^{n+1}_R(M,M)$
is not injective: $E_{n+1}\ne0$ while $q_2(E_{n+1})=0$.

Source: derived here. -/
lemma sum_recovery_not_injective (n : ℕ) :
    ¬ Function.Injective
      (Ext.naturalCoefficientRecovery doubling diagonal sumTrace M M (n + 1)) := by
  intro hi
  apply doubledExtClass_ne_zero n
  apply hi
  rw [sum_recovery_doubledExtClass, map_zero]

/-- **The original sum trace and first-projection recovery differ in every positive degree.**
For the mod-four self-extension family $e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ on
$M=\mathbb Z/2$, the actual maps $q_2$ and $q_1$ from the doubled Ext group are
unequal: their values on $E_{n+1}$ are zero and $e_{n+1}\ne0$.

Source: derived here. -/
lemma sum_recovery_ne_first (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal sumTrace M M (n + 1) ≠
      Ext.naturalCoefficientRecovery doubling diagonal firstProjection M M (n + 1) := by
  intro h
  have he := congrArg (fun q => q (doubledExtClass n)) h
  rw [sum_recovery_doubledExtClass, first_recovery_doubledExtClass] at he
  exact higherExtClass_ne_zero n he.symm

/-- **The actual signed connecting map is retained by first-projection recovery.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$, $S=(M\xrightarrow{1\mapsto2}R\xrightarrow{\rho}M)$,
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ and $E_{n+1}=F_*e_{n+1}$ for $F(X)=X\times X$.
With the native sign $(-1)^{n+2}$, one has
$q_1(\delta_{F(S)}E_{n+1})=\delta_S(e_{n+1})$ in degree $n+2$.

Source: derived here. -/
lemma first_recovery_signed_boundary (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal firstProjection M M (n + 2)
        (Ext.δ (hS.map_of_exact doubling) (n + 1) (n + 2) rfl (doubledExtClass n)) =
      Ext.δ hS (n + 1) (n + 2) rfl (higherExtClass n) := by
  rw [Ext.naturalCoefficientRecovery_signedConnecting, first_recovery_doubledExtClass]

/-- **The degree-two trace kills the actual signed connecting image.**
For the original mod-four self-extension of $M=\mathbb Z/2$, use
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$ and $E_{n+1}=F_*e_{n+1}$ with $F(X)=X\times X$.
The original sum-trace recovery satisfies $q_2(\delta_{F(S)}E_{n+1})=0$
in degree $n+2$, with the same native connecting sign.

Source: derived here. -/
lemma sum_recovery_signed_boundary (n : ℕ) :
    Ext.naturalCoefficientRecovery doubling diagonal sumTrace M M (n + 2)
        (Ext.δ (hS.map_of_exact doubling) (n + 1) (n + 2) rfl (doubledExtClass n)) = 0 := by
  rw [Ext.naturalCoefficientRecovery_signedConnecting, sum_recovery_doubledExtClass, map_zero]

/-- **The actual sum trace intertwines the original covariant connecting maps.**
Let $R=\mathbb Z/4$, $M=\mathbb Z/2$ with its quotient action,
$S=(M\xrightarrow{1\mapsto2}R\xrightarrow{\rho}M)$ and
$e_1=[S]$, $e_{r+2}=[S];e_{r+1}$. For $F(X)=X\times X$,
$E_{n+1}=F_*e_{n+1}$ and the actual trace $t_X(x,y)=x+y$, one has
$(E_{n+1};[F(S)]);[t_M]=(E_{n+1};[t_M]);[S]$ in
$\operatorname{Ext}^{n+2}_R(FM,M)$.

Source: derived here. -/
lemma sum_trace_covariant_connecting_rectangle (n : ℕ) :
    ((doubledExtClass n).comp (hS.map_of_exact doubling).extClass rfl).comp
        (Ext.mk₀ (sumTrace.app M)) (add_zero (n + 2)) =
      ((doubledExtClass n).comp (Ext.mk₀ (sumTrace.app M)) (add_zero (n + 1))).comp
        hS.extClass rfl := by
  simpa only [Functor.map_id, Category.id_comp, ← Ext.mapExactFunctor_extClass,
    Ext.id_mapExactFunctor] using
    Ext.mixedFunctor_covariantConnecting_rectangle doubling (𝟭 C) sumTrace hS hS (𝟙 S)
      rfl (doubledExtClass n)

end MathlibExtTest.ExactDoublingModFourCoefficient
