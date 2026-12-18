/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedBoundaryReflection
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyIntegerCoefficients
public import MathlibExtTest.CategoryTheory.Abelian.ModFourInjectiveModelExactFunctorTests
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Nonflat mod-four quotient classes under the native mapped cohomology map

The original quotient module $\mathbb Z/2$ over $\mathbb Z/4$ is not flat. Its
finite presentation would make a flat module projective; a splitting of the actual
short exact sequence would give a retraction sending two to one, contradicting the
original linear-map value at two. The native positive Yoneda powers give nonzero
cohomology classes in every actual injective model. Full faithful additive transport
retains nonzeroness, and actual integer-two and integer-three coefficient maps act
by zero and identity on the mapped quotient classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourMappedCohomologyQuotient

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourInjectiveModelExactFunctor

/-- **The actual mod-four quotient module is not projective.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$ with reduction action,
$M=\operatorname{ModuleCat.of}_R(M_0)$ and $P=\operatorname{ModuleCat.of}_R(R)$.
The original proved sequence $M\xrightarrow{i}P\xrightarrow{p}M$ has $i(1)=2$
and $p$ reduction. If $M$ were projective, its native splitting would give a
retraction $r:P\to M$ with $r(2)=1$, contradicting the proved $r(2)=0$.

Source: derived here. -/
lemma quotient_not_projective : ¬ Projective M := by
  intro hM
  letI := hM
  let s : S.Splitting := hS.splittingOfProjective
  have h : s.r (i (1 : M₀)) = 1 := by
    exact congrArg (fun f : M ⟶ M => f (1 : M₀)) s.f_r
  rw [i_one, map_two_zero] at h
  exact (by decide : (0 : M₀) ≠ 1) h

/-- **The actual quotient module is finitely presented over the original mod-four ring.**
For $R=\mathbb Z/4$ and $M_0=\mathbb Z/2$ with reduction action, the original
surjective linear map $p:R\to M_0$ has finitely generated kernel because its
carrier is finite. Quotienting the free rank-one module therefore earns
$\operatorname{FinitePresentation}_R(M_0)$.

Source: derived here. -/
lemma quotient_finitePresentation : Module.FinitePresentation R M₀ :=
  Module.finitePresentation_of_surjective p.hom
    ((ModuleCat.epi_iff_surjective p).1 (inferInstance : Epi p)) Submodule.FG.of_finite

/-- **The original mod-four quotient module is not flat.**
Let $R=\mathbb Z/4$ and $M_0=\mathbb Z/2$ with reduction action. Its finite
presentation is earned from the actual quotient $p:R\to M_0$ and finite kernel.
Native flatness of a finitely presented module would imply projectivity, which
contradicts the original short exact sequence with $i(1)=2$ and $p$ reduction.
Thus $\neg\operatorname{Flat}_R(M_0)$; no flatness premise is used for nonzero classes.

Source: derived here. -/
lemma quotient_not_flat : ¬ Module.Flat R M₀ := by
  intro h
  letI := h
  letI := quotient_finitePresentation
  letI : Module.Projective R M₀ := Module.Flat.projective_of_finitePresentation
  exact quotient_not_projective (inferInstance : Projective M)

universe uD vD

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive] (I : InjectiveResolution M)

/-- **The original positive class has an actual mapped cohomology quotient value.**
Fix $R=\mathbb Z/4$, nonflat quotient module $M=\mathbb Z/2$ with reduction action,
an actual injective resolution $I$ of $M$, additive $\Phi:C\to D$ into preadditive
$D$ with independent worlds, and $n\in\mathbb N$. Let $e_1=[M\xrightarrow{1\mapsto2}R\to M]$,
$e_{r+2}=e_1;e_{r+1}$, and let $z_{I,n}$ be the native cocycle with readout $e_{n+1}$.
Define $x_{\Phi,I,n}=H^{n+1}_\Phi[z_{I,n}]$ in the original mapped quotient.

Source: derived here. -/
def positiveMappedClass (n : ℕ) :
    CohomologyClass ((Φ.mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj M))
      ((Φ.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) ((n + 1 : ℕ) : ℤ) :=
  CohomologyClass.mapFunctorAddHom Φ (.mk (positiveCocycle I n))

/-- **Integer two kills the actual mapped positive quotient class.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual injective model $I$,
additive $\Phi:C\to D$ with independent worlds and $n\in\mathbb N$, the class
$x_{\Phi,I,n}=H^{n+1}_\Phi[z_{I,n}]$ satisfies $2x_{\Phi,I,n}=0$.
Here $z_{I,n}$ represents the original Yoneda power of $M\xrightarrow{1\mapsto2}R\to M$,
and $2\in\mathbb Z$ acts on the native additive quotient.

Source: derived here. -/
lemma two_positiveMappedClass (n : ℕ) : (2 : ℤ) • positiveMappedClass Φ I n = 0 := by
  dsimp only [positiveMappedClass]
  rw [← map_zsmul, two_positiveCocycle_class I n, map_zero]

/-- **Integer three fixes the same actual mapped positive quotient class.**
For $R=\mathbb Z/4$, quotient module $M=\mathbb Z/2$, actual model $I$, additive
$\Phi:C\to D$ and $n\in\mathbb N$, the original mapped class
$x_{\Phi,I,n}=H^{n+1}_\Phi[z_{I,n}]$ obeys $3x_{\Phi,I,n}=x_{\Phi,I,n}$.
The cocycle represents $e_{n+1}$ with $e_1=[M\xrightarrow{1\mapsto2}R\to M]$
and $e_{r+2}=e_1;e_{r+1}$; the scalar is the integer additive action.

Source: derived here. -/
lemma three_positiveMappedClass (n : ℕ) : (3 : ℤ) • positiveMappedClass Φ I n =
    positiveMappedClass Φ I n := by
  dsimp only [positiveMappedClass]
  rw [← map_zsmul, three_positiveCocycle_class I n]

/-- **Full faithful additive transport keeps every original positive quotient class nonzero.**
Fix the actual nonflat $R=\mathbb Z/4$ quotient module $M=\mathbb Z/2$, an
injective model $I$, full faithful additive $\Phi:C\to D$ and $n\in\mathbb N$.
The native original class $[z_{I,n}]$ reads as the nonzero Yoneda power $e_{n+1}$.
Actual incoming-boundary primitive reflection therefore proves
$x_{\Phi,I,n}=H^{n+1}_\Phi[z_{I,n}]\ne0$.

Source: derived here. -/
lemma positiveMappedClass_ne_zero [Φ.Full] [Φ.Faithful] (n : ℕ) :
    positiveMappedClass Φ I n ≠ 0 :=
  CohomologyClass.mapFunctorAddHom_ne_zero Φ (.mk (positiveCocycle I n))
    (positiveCocycle_class_ne_zero I n)

/-- **The original integer identity coefficient is an actual natural transformation.**
Fix the quotient-module category $C=\operatorname{ModuleCat}_{\mathbb Z/4}$,
preadditive $D$ with independent worlds, additive $\Phi:C\to D$ and $r\in\mathbb Z$.
Define $\tau_r:\Phi\to\Phi$ by $(\tau_r)_X=r\,\mathrm{id}_{\Phi X}$.
Native bilinearity proves its original naturality equation.

Source: derived here. -/
def integerCoefficient (r : ℤ) : Φ ⟶ Φ where
  app X := r • 𝟙 (Φ.obj X)
  naturality X Y f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- **The induced integer coefficient uses the actual mapped complex identity.**
For additive $\Phi:C\to D$, $r\in\mathbb Z$ and integer complex $L$ over
$C=\operatorname{ModuleCat}_{\mathbb Z/4}$, the native induced complex component
of $\tau_r$ is exactly $r\,\mathrm{id}_{\Phi_{\mathrm{HC}}L}$.

Source: derived here. -/
lemma integerCoefficient_complex (r : ℤ) (L : CochainComplex C ℤ) :
    ((integerCoefficient Φ r).mapHomologicalComplex (.up ℤ)).app L =
      r • 𝟙 ((Φ.mapHomologicalComplex (.up ℤ)).obj L) := by
  ext i
  change r • (𝟙 (Φ.obj (L.X i))) =
    (r • 𝟙 ((Φ.mapHomologicalComplex (.up ℤ)).obj L)).f i
  rw [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f]

/-- **The actual integer coefficient acts on the mapped quotient by its integer.**
For the original $R=\mathbb Z/4$ quotient $M=\mathbb Z/2$, actual model $I$,
additive $\Phi:C\to D$, $r\in\mathbb Z$ and $n\in\mathbb N$, the actual induced
target component of $\tau_r$ satisfies
$(\tau_{r,I})_*x_{\Phi,I,n}=r x_{\Phi,I,n}$ on the native quotient.

Source: derived here. -/
lemma integerCoefficient_positiveMappedClass (r : ℤ) (n : ℕ) :
    CohomologyClass.postcompAddHom
        (((integerCoefficient Φ r).mapHomologicalComplex (.up ℤ)).app I.cochainComplex)
        (positiveMappedClass Φ I n) = r • positiveMappedClass Φ I n := by
  rw [integerCoefficient_complex, CohomologyClass.postcompAddHom_integer_identity]

/-- **The actual noninvertible integer-two coefficient kills a mapped positive class.**
Fix the nonflat $\mathbb Z/4$ quotient $M=\mathbb Z/2$, actual model $I$, additive
$\Phi:C\to D$ and $n\in\mathbb N$. For the original natural coefficient
$(\tau_2)_X=2\,\mathrm{id}_{\Phi X}$, its target quotient action gives
$(\tau_{2,I})_*x_{\Phi,I,n}=0$. Under full faithful $\Phi$, the input class is nonzero.

Source: derived here. -/
lemma twoCoefficient_positiveMappedClass_zero (n : ℕ) :
    CohomologyClass.postcompAddHom
        (((integerCoefficient Φ 2).mapHomologicalComplex (.up ℤ)).app I.cochainComplex)
        (positiveMappedClass Φ I n) = 0 := by
  rw [integerCoefficient_positiveMappedClass, two_positiveMappedClass]

/-- **The actual integer-three coefficient fixes the mapped positive class.**
For the nonflat $\mathbb Z/4$ quotient $M=\mathbb Z/2$, actual model $I$, additive
$\Phi:C\to D$ and $n\in\mathbb N$, the original coefficient
$(\tau_3)_X=3\,\mathrm{id}_{\Phi X}$ satisfies
$(\tau_{3,I})_*x_{\Phi,I,n}=x_{\Phi,I,n}$, which is nonzero for full faithful $\Phi$.

Source: derived here. -/
lemma threeCoefficient_positiveMappedClass_self (n : ℕ) :
    CohomologyClass.postcompAddHom
        (((integerCoefficient Φ 3).mapHomologicalComplex (.up ℤ)).app I.cochainComplex)
        (positiveMappedClass Φ I n) = positiveMappedClass Φ I n := by
  rw [integerCoefficient_positiveMappedClass, three_positiveMappedClass]

end MathlibExtTest.ModFourMappedCohomologyQuotient
