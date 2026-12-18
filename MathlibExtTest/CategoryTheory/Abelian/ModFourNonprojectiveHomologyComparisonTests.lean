/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleSourceHomologyComparison
public import MathlibExtTest.CategoryTheory.Abelian.ModFourDoubleComplexProjectiveTests

/-!
# A genuine nonprojective kernel of the ordinary homology comparison

The original unbounded mod-four complex with differential two is exact. From
the actual quotient module M=ZMod2, the native inclusion i(1)=2 defines a nonzero
single-source cohomology class in every integer degree. Every incoming primitive
has zero composite with the original differential, so this class is not a boundary.
The arbitrary-source comparison kills it because the original homology is zero.
This earns noninjectivity of that comparison and nonprojectivity of the source.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonprojectiveHomologyComparison

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective

private lemma source_two_identity_zero : (2 : ℤ) • 𝟙 M = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • x = (0 : M₀)
  exact (by decide : ∀ x : M₀, (2 : ℤ) • x = 0) x

private lemma source_map_double_zero (f : M ⟶ P) : f ≫ double = 0 := by
  calc
    f ≫ double = ((2 : ℤ) • 𝟙 M) ≫ f := by
      simp only [double, comp_zsmul, Category.comp_id, zsmul_comp, Category.id_comp]
    _ = 0 := by rw [source_two_identity_zero, zero_comp]

private lemma inclusion_ne_zero : i ≠ 0 := by
  intro h
  have he := congrArg (fun f : M ⟶ P => f (1 : M₀)) h
  change i (1 : M₀) = (0 : R) at he
  rw [i_one] at he
  exact (by decide : (2 : R) ≠ 0) he

private lemma inclusion_is_cycle (n : ℤ) : i ≫ doubleComplex.d n (n + 1) = 0 := by
  rw [doubleComplex_d]
  exact source_map_double_zero i

/-- **The actual inclusion defines a single-source class in every original integer degree.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, free $P=R$,
the original $i:M\to P$ with $i(1)=2$, and $K^n=P,d^{n,n+1}=2$.
For $n\in\mathbb Z$, the actual cycle $i;d=0$ defines
$z_n=[i]\in H^n\operatorname{Hom}(M[0],K)$. Its source is the actual quotient module.

Source: derived here. -/
def nonprojectiveClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj M) doubleComplex n :=
  .mk (Cocycle.fromSingleMk i (zero_add n) (n + 1) rfl (inclusion_is_cycle n))

/-- **The original nonprojective-source class is not a boundary in any integer degree.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, $P=R$, actual
$i:M\to P$ with $i(1)=2$, original $K^n=P,d=2$ and $n\in\mathbb Z$,
the native $z_n=[i]\in H^n\operatorname{Hom}(M[0],K)$ is nonzero.
Every original $g:M\to K^{n-1}=P$ has $g;d=0$, while $i\ne0$.

Source: derived here. -/
lemma nonprojectiveClass_ne_zero (n : ℤ) : nonprojectiveClass n ≠ 0 := by
  intro hz
  change CohomologyClass.mk
      (Cocycle.fromSingleMk i (zero_add n) (n + 1) rfl (inclusion_is_cycle n)) = 0 at hz
  have hb := (CohomologyClass.mk_eq_zero_iff _).1 hz
  obtain ⟨g, hg⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff i (zero_add n)
    (n + 1) rfl (inclusion_is_cycle n) (n - 1) (by simp)).1 hb
  rw [doubleComplex_d_prev] at hg
  exact inclusion_ne_zero (hg.symm.trans (source_map_double_zero g))

/-- **The arbitrary-source comparison kills the actual nonzero class of the exact complex.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, free $P=R$,
$i(1)=2$, the original exact integer complex $K^n=P,d=2$ and $n\in\mathbb Z$.
Its native homology $H^n(K)$ is zero, so the earned additive comparison satisfies
$\sigma_{M,K,n}(z_n)=0$ for the original nonzero $z_n=[i]$.
Exactness of $K$ is the published calculation, with its actual nonzero differential.

Source: derived here. -/
lemma comparison_nonprojectiveClass_zero (n : ℤ) :
    singleSourceHomologyComparison M doubleComplex n (nonprojectiveClass n) = 0 := by
  have h := (HomologicalComplex.exactAt_iff_isZero_homology doubleComplex n).1
    (doubleComplex_exactAt n)
  exact IsZero.eq_of_tgt h _ _

/-- **The actual arbitrary-source homology comparison has a nonzero kernel in every degree.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action, $P=R$, $i(1)=2$
and the original exact $K^n=P,d=2$, fix $n\in\mathbb Z$.
The earned $\sigma_{M,K,n}:H^n\operatorname{Hom}(M[0],K)\to\operatorname{Hom}(M,H^nK)$
is not injective: it maps the native $z_n=[i]\ne0$ and the zero class to zero.
No projectivity or zero-differential outcome is assumed.

Source: derived here. -/
lemma comparison_not_injective (n : ℤ) :
    ¬ Function.Injective (singleSourceHomologyComparison M doubleComplex n) := by
  intro h
  apply nonprojectiveClass_ne_zero n
  apply h
  rw [comparison_nonprojectiveClass_zero, map_zero]

/-- **The actual comparison kernel earns nonprojectivity of the quotient source.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$ with reduction action and the original exact
complex $K^n=R,d=2$. The computed native class $z_0=[i]$ is nonzero and killed by
$\sigma_{M,K,0}$. If $M$ were projective, the proved comparison/canonical-reader
agreement would identify this map with an additive equivalence. Thus $M$ is not projective.

Source: derived here. -/
lemma quotient_source_not_projective : ¬ Projective M := by
  intro h
  letI := h
  apply comparison_not_injective 0
  rw [singleSourceHomologyComparison_eq_projectiveReader]
  exact (projectiveHomologyReader M doubleComplex 0).injective

end MathlibExtTest.ModFourNonprojectiveHomologyComparison
