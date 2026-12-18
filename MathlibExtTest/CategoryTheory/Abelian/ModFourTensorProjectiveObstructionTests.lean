/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveCoefficientObstruction
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveZeroQuasiIso
public import MathlibExtTest.CategoryTheory.Abelian.ModFourDoubleComplexProjectiveTests
public import MathlibExtTest.CategoryTheory.Abelian.ModFourChosenModelCoefficientTests
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Actual nonflat tensor coefficients create projective-source quotient obstructions

The original complex has the free mod-four module in every integer degree and
multiplication by two as each nonzero differential. It is exact. Tensoring with
the actual nonflat quotient module $\mathbb Z/2$ maps those differentials to zero.
The native right unitor identifies each mapped term with $\mathbb Z/2$.
The actual quotient map from the free generator therefore gives a nonzero native
cohomology class in every degree. Each class is outside the canonical coefficient
test image, and proves the mapped complex is not exact at that degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTensorProjectiveObstruction

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourMappedCohomologyQuotient
open MathlibExtTest.ModFourChosenModelCoefficient
open MathlibExtTest.ModFourDoubleComplexProjective

/-- **The actual coefficient functor is native tensoring by the nonflat mod-four quotient.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R$ and $M=\mathbb Z/2$ with
reduction action. Let $T:C\to C$ be the native functor $M\otimes_R-$.
It is additive and preserves finite colimits by the native monoidal closed
structure; no preservation of finite limits is assumed.

Source: derived here. -/
def tensorCoefficient : C ⥤ C := MonoidalCategory.tensorLeft M

instance tensorCoefficient_additive : tensorCoefficient.Additive :=
  inferInstanceAs (MonoidalCategory.tensorLeft M).Additive

instance tensorCoefficient_preservesFiniteColimits : PreservesFiniteColimits tensorCoefficient :=
  inferInstanceAs (PreservesFiniteColimits (MonoidalCategory.tensorLeft M))

/-- **The mapped free generator has the actual native tensor-unit comparison.**
For $R=\mathbb Z/4$, $P=R$ and $M=\mathbb Z/2$ with reduction action,
the native right unitor gives $\rho:M\otimes_R P\cong M$.
This is the actual monoidal unit comparison for $T(P)$.

Source: derived here. -/
def coefficientUnitIso : tensorCoefficient.obj P ≅ M := ρ_ M

/-- **The mapped generator is not projective in the original module category.**
Fix $R=\mathbb Z/4$, $P=R$, nonprojective quotient $M=\mathbb Z/2$ and
$T=M\otimes_R-$. If $T(P)$ were projective, the actual native unitor
$\rho:T(P)\cong M$ would make $M$ projective, contradicting the original
short exact sequence with inclusion $1\mapsto2$ and quotient reduction.

Source: derived here. -/
lemma mapped_generator_not_projective : ¬ Projective (tensorCoefficient.obj P) := by
  intro h
  exact quotient_not_projective (Projective.of_iso coefficientUnitIso h)

/-- **The original double differential maps to zero under the actual tensor coefficient.**
For $R=\mathbb Z/4$, $P=R$, $M=\mathbb Z/2$ and $T=M\otimes_R-$, let
$d_2=2\,\mathrm{id}_P$. Additivity maps it to $2\,\mathrm{id}_{T(P)}$.
The actual native unitor and the original equation $2\,\mathrm{id}_M=0$
then prove $T(d_2)=0$ as a module morphism.

Source: derived here. -/
lemma tensor_double_zero : tensorCoefficient.map double = 0 := by
  rw [double, Functor.map_zsmul, Functor.map_id]
  apply (cancel_mono coefficientUnitIso.hom).1
  rw [Preadditive.zsmul_comp, Category.id_comp, zero_comp]
  calc
    (2 : ℤ) • coefficientUnitIso.hom =
        coefficientUnitIso.hom ≫ ((2 : ℤ) • 𝟙 M) := by
          simp only [Preadditive.comp_zsmul, Category.comp_id]
    _ = 0 := by rw [two_identity_zero, comp_zero]

/-- **The actual mapped unbounded complex is obtained by applying the native tensor functor.**
Fix the original $R=\mathbb Z/4$ complex $K$ with $K^n=P=R$ and
$d^{n,n+1}=2\,\mathrm{id}_P$ in every integer degree. Define the actual
$T(K)$ using $T=M\otimes_R-$ with $M=\mathbb Z/2$ and its original quotient action.

Source: derived here. -/
def mappedDoubleComplex : CochainComplex C ℤ :=
  (tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj doubleComplex

/-- **Every successor differential of the actual mapped complex is zero.**
For the original unbounded double complex $K$ over $R=\mathbb Z/4$,
the actual coefficient $T=M\otimes_R-$ with $M=\mathbb Z/2$ satisfies
$(T K).d(n,n+1)=T(d_2)=0$ for every $n\in\mathbb Z$.

Source: derived here. -/
lemma mappedDoubleComplex_d (n : ℤ) : mappedDoubleComplex.d n (n + 1) = 0 := by
  change tensorCoefficient.map (doubleComplex.d n (n + 1)) = 0
  rw [doubleComplex_d, tensor_double_zero]

/-- **Every predecessor differential of the actual mapped complex is zero.**
For $R=\mathbb Z/4$, original double complex $K$, coefficient $T=M\otimes_R-$,
and integer $n$, one has $(T K).d(n-1,n)=0$ using the original index relation.

Source: derived here. -/
lemma mappedDoubleComplex_d_prev (n : ℤ) : mappedDoubleComplex.d (n - 1) n = 0 := by
  change tensorCoefficient.map (doubleComplex.d (n - 1) n) = 0
  rw [doubleComplex_d_prev, tensor_double_zero]

/-- **The original quotient gives an actual coefficient from the free generator to its image.**
Fix $R=\mathbb Z/4$, $P=R$, $M=\mathbb Z/2$, the original quotient
$p:P\to M$ and native unitor $\rho:T(P)\cong M$. Define
$a=p;\rho^{-1}:P\to T(P)$. Its original value at one is nonzero.

Source: derived here. -/
def unitCoefficient : P ⟶ tensorCoefficient.obj P := p ≫ coefficientUnitIso.inv

/-- **The actual free-generator coefficient is nonzero.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, original quotient $p:P\to M$
and native unitor $\rho:T(P)\cong M$, the coefficient $a=p;\rho^{-1}$ is nonzero:
otherwise cancellation of $\rho^{-1}$ would give $p=0$, contradicting $p(1)=1$.

Source: derived here. -/
lemma unitCoefficient_ne_zero : unitCoefficient ≠ 0 := by
  intro h
  have hp : p = 0 := (cancel_mono coefficientUnitIso.inv).1 (by
    change unitCoefficient = 0 ≫ coefficientUnitIso.inv
    rw [h, zero_comp])
  have e := congrArg (fun f : P ⟶ M => f (1 : R)) hp
  have e₁ : (1 : M₀) = 0 := by simpa only [p_intCast 1] using e
  exact (by decide : (1 : M₀) ≠ 0) e₁

/-- **The actual coefficient defines a native cocycle in every mapped integer degree.**
Fix $R=\mathbb Z/4$, free generator $P=R$, actual coefficient $T=M\otimes_R-$,
$M=\mathbb Z/2$, original complex $K$ and $a=p;\rho^{-1}:P\to T(P)$.
For every $n\in\mathbb Z$, the actual outgoing differential of $T(K)$ is zero,
so the native single-complex constructor gives $z_n\in Z^n\operatorname{Hom}(P[0],T K)$
with original cycle map $a:P\to (T K)^n$.

Source: derived here. -/
def tensorObstructionCocycle (n : ℤ) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj P) mappedDoubleComplex n :=
  Cocycle.fromSingleMk (K := mappedDoubleComplex) unitCoefficient (zero_add n)
    (n + 1) rfl (by rw [mappedDoubleComplex_d, comp_zero])

/-- **The original mapped tensor cocycle has its native quotient class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, actual mapped double complex
$T(K)$ and $a=p;\rho^{-1}$, define $y_n=[z_n]$ in
$H^n\operatorname{Hom}(P[0],T K)$ for every integer $n$.

Source: derived here. -/
def tensorObstructionClass (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) mappedDoubleComplex n :=
  CohomologyClass.mk (tensorObstructionCocycle n)

/-- **Each actual tensor obstruction class is nonzero in its original quotient.**
Fix the unbounded $R=\mathbb Z/4$ double complex $K$, nonflat quotient $M=\mathbb Z/2$,
$T=M\otimes_R-$ and $a=p;\rho^{-1}\ne0$. For every $n\in\mathbb Z$,
$y_n=[z_n]\ne0$: a native incoming primitive would satisfy
$g;(T K).d(n-1,n)=a$, while that actual differential is zero.

Source: derived here. -/
lemma tensorObstructionClass_ne_zero (n : ℤ) : tensorObstructionClass n ≠ 0 := by
  intro h
  change CohomologyClass.mk (tensorObstructionCocycle n) = 0 at h
  have hb := (CohomologyClass.mk_eq_zero_iff (tensorObstructionCocycle n)).1 h
  obtain ⟨g, hg⟩ := (Cocycle.fromSingleMk_mem_coboundaries_iff (K := mappedDoubleComplex)
    unitCoefficient (zero_add n) (n + 1) rfl
    (by rw [mappedDoubleComplex_d, comp_zero]) (n - 1) (by omega)).1 hb
  rw [mappedDoubleComplex_d_prev, comp_zero] at hg
  exact unitCoefficient_ne_zero hg.symm

/-- **The actual nonflat coefficient destroys exactness in every mapped integer degree.**
For the original exact unbounded double complex $K$ over $R=\mathbb Z/4$ and
$T=M\otimes_R-$ with $M=\mathbb Z/2$, each original nonzero class
$y_n\in H^n\operatorname{Hom}(P[0],T K)$ is detected by the native projective
free generator $P$. Thus $T(K)$ is not exact at any integer $n$.

Source: derived here. -/
lemma mappedDoubleComplex_not_exactAt (n : ℤ) : ¬ mappedDoubleComplex.ExactAt n :=
  target_projective_class_obstructs_exactAt tensorCoefficient P
    (tensorObstructionClass n) (tensorObstructionClass_ne_zero n)

/-- **The actual mapped homology object is nonzero in every integer degree.**
Fix $R=\mathbb Z/4$, original exact double complex $K$ and nonflat tensor
coefficient $T=M\otimes_R-$ with $M=\mathbb Z/2$. The original native object
$H^n(T K)$ is not zero for any $n\in\mathbb Z$, by its projective-source class $y_n$.

Source: derived here. -/
lemma mappedDoubleComplex_homology_not_isZero (n : ℤ) :
    ¬ IsZero (mappedDoubleComplex.homology n) := by
  intro h
  exact mappedDoubleComplex_not_exactAt n
    ((mappedDoubleComplex.exactAt_iff_isZero_homology n).2 h)

/-- **The canonical coefficient test from the exact source cannot reach the actual obstruction.**
Fix $R=\mathbb Z/4$, free projective generator $P=R$, original exact complex $K$,
nonflat coefficient $T=M\otimes_R-$, $M=\mathbb Z/2$, and $a=p;\rho^{-1}$.
For every integer $n$, the original canonical quotient test
$x\mapsto a[0]^*((\chi_P^{-1})^*(H^n_T x))$ is not surjective onto
$H^n\operatorname{Hom}(P[0],T K)$, since $y_n\ne0$ is outside its image.

Source: derived here. -/
lemma tensorCoefficient_test_not_surjective (n : ℤ) :
    ¬ Function.Surjective (fun x :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) doubleComplex n =>
        CohomologyClass.precompAddHom ((CochainComplex.singleFunctor C 0).map unitCoefficient)
          (CohomologyClass.precompAddHom
            ((tensorCoefficient.mapCochainComplexSingleFunctor 0).inv.app P)
              (CohomologyClass.mapFunctorAddHom tensorCoefficient x))) :=
  projective_coefficient_test_not_surjective tensorCoefficient P P unitCoefficient
    (doubleComplex_exactAt n) (tensorObstructionClass n) (tensorObstructionClass_ne_zero n)

/-- **The actual coefficient obstruction proves failure of finite-limit preservation.**
For $R=\mathbb Z/4$, nonflat quotient $M=\mathbb Z/2$ and native
$T=M\otimes_R-$, finite colimits are preserved by the native adjunction. The
original exact double complex and its actual nonzero mapped projective-source
class in degree zero prove $\neg\operatorname{PreservesFiniteLimits}(T)$.

Source: derived here. -/
lemma tensorCoefficient_not_preservesFiniteLimits : ¬ PreservesFiniteLimits tensorCoefficient :=
  target_projective_obstruction_not_preservesFiniteLimits tensorCoefficient P
    (doubleComplex_exactAt 0) (tensorObstructionClass 0) (tensorObstructionClass_ne_zero 0)

/-- **The original map from zero is a native quasi-isomorphism detected by the finite generator.**
Fix $R=\mathbb Z/4$ and original unbounded complex $K^n=R$, $d^{n,n+1}=2$.
The actual finite projective family constantly $P=R$ detects its original
cohomology quotients as zero in every degree. Hence the original native map
$0:0\to K$ is a quasi-isomorphism.

Source: derived here. -/
lemma zero_to_doubleComplex_quasiIso :
    QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex) := by
  apply (quasiIso_zero_to_iff_projective_family_quotients doubleComplex
    (fun (_ : Fin 1) => P) finiteProjectiveFamily_separating).2
  intro n j x
  exact doubleComplex_projective_quotient_zero P n x

/-- **The actual tensor coefficient fails to preserve this original quasi-isomorphism.**
For $R=\mathbb Z/4$, exact unbounded double complex $K$, actual nonflat quotient
$M=\mathbb Z/2$ and $T=M\otimes_R-$, the mapped original morphism
$T(0\to K):T(0)\to T(K)$ is not a native quasi-isomorphism. The mapped source is
exact because its terms are zero; the actual target obstruction $y_0\ne0$ prevents
target exactness. Thus the failure is proved on one specified original map.

Source: derived here. -/
lemma tensor_zero_to_doubleComplex_not_quasiIso :
    ¬ QuasiIso ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).map
      (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex)) := by
  intro h
  letI := h
  have hzero : IsZero (tensorCoefficient.obj (0 : C)) := by
    rw [IsZero.iff_id_eq_zero]
    rw [← tensorCoefficient.map_id, (isZero_zero C).eq_of_src (𝟙 (0 : C)) 0,
      tensorCoefficient.map_zero]
  have hsource : ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).obj
      (0 : CochainComplex C ℤ)).ExactAt 0 :=
    HomologicalComplex.ExactAt.of_isZero (by
      change IsZero (tensorCoefficient.obj (0 : C))
      exact hzero)
  have htarget := (HomologicalComplex.quasiIsoAt_iff_exactAt
    ((tensorCoefficient.mapHomologicalComplex (.up ℤ)).map
      (0 : (0 : CochainComplex C ℤ) ⟶ doubleComplex)) 0 hsource).1
        (inferInstance : QuasiIsoAt _ 0)
  exact mappedDoubleComplex_not_exactAt 0 htarget

end MathlibExtTest.ModFourTensorProjectiveObstruction
