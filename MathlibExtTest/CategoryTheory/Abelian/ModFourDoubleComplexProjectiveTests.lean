/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveQuotientHomologyDetection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourMappedCohomologyQuotientTests
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Omega

/-!
# An actual unbounded exact mod-four complex detected by finite projective generators

Every integer degree is the original free module $\mathbb Z/4$ and every differential
is multiplication by two. Its differential is genuinely nonzero, its square is zero,
and every cycle has an incoming primitive. The original free rank-one module is a
projective separator, so the one-element finite projective family detects exactness
and annihilates all the original single-source cohomology quotient classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourDoubleComplexProjective

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourMappedCohomologyQuotient

/-- **The actual free rank-one mod-four object is a native projective separator.**
Let $R=\mathbb Z/4$ and $P=\operatorname{ModuleCat.of}_R(R)$ in
$C=\operatorname{ModuleCat}_R$. The native free-module instance makes $P$
projective. A map $P\to X$ carrying one to each original element of $X$ separates
all module morphisms, so the actual native object $P$ is a separator.

Source: derived here. -/
lemma freeRankOne_separator : IsSeparator P := by
  apply (isSeparator_def P).2
  intro X Y f g h
  ext x
  let a : P ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
  have e := congrArg (fun k : P ⟶ Y => k (1 : R)) (h a)
  change f ((1 : R) • x) = g ((1 : R) • x) at e
  simpa only [one_smul] using e

/-- **The one-element native projective family is separating.**
For $R=\mathbb Z/4$, the finite family indexed by $\operatorname{Fin}(1)$ is
constantly $P=\operatorname{ModuleCat.of}_R(R)$. Every member is natively projective,
and its object range is separating by the original free rank-one separator.

Source: derived here. -/
lemma finiteProjectiveFamily_separating :
    ObjectProperty.IsSeparating (.ofObj (fun (_ : Fin 1) => P)) := by
  intro X Y f g h
  apply freeRankOne_separator.def f g
  intro a
  exact h P (ObjectProperty.ofObj_apply (fun (_ : Fin 1) => P) 0) a

/-- **The original integer-two differential on the free mod-four module.**
Fix $R=\mathbb Z/4$ and free rank-one $P$. Define $d_2:P\to P$ as the original
integer scalar $(2:\mathbb Z)\,\mathrm{id}_P$, so $d_2(x)=2x$ in $R$.

Source: derived here. -/
def double : P ⟶ P := (2 : ℤ) • 𝟙 P

/-- **The original differential has its actual ring multiplication formula.**
For $R=\mathbb Z/4$, free rank-one $P$ and $d_2=(2:\mathbb Z)\,\mathrm{id}_P$,
one has $d_2(x)=(2:R)x$ for every original element $x\in R$.

Source: derived here. -/
lemma double_apply (x : R) : double x = (2 : R) * x := by
  change (2 : ℤ) • x = (2 : R) * x
  simp only [two_smul, two_mul]

/-- **The original nonzero differential has square zero over the mod-four ring.**
For $R=\mathbb Z/4$ and $d_2:P\to P$, the actual composition is $d_2;d_2=0$
because $2\cdot2=0$ in $R$.

Source: derived here. -/
lemma double_square : double ≫ double = 0 := by
  ext x
  change double (double x) = 0
  rw [double_apply, double_apply, ← mul_assoc]
  norm_num

/-- **The original differential is genuinely nonzero.**
Fix $R=\mathbb Z/4$, free rank-one $P$ and $d_2=(2:\mathbb Z)\,\mathrm{id}_P$.
Its original value $d_2(1)=2\ne0$ proves $d_2\ne0$ as a module morphism.

Source: derived here. -/
lemma double_ne_zero : double ≠ 0 := by
  intro h
  have e := congrArg (fun f : P ⟶ P => f (1 : R)) h
  change double (1 : R) = 0 at e
  rw [double_apply, mul_one] at e
  exact (by decide : (2 : R) ≠ 0) e

/-- **The actual unbounded complex has the original free module and double in every degree.**
Let $R=\mathbb Z/4$, $P$ the native free rank-one object, and $d_2=2\,\mathrm{id}_P$
with proved square zero. Define integer complex $K$ by $K^n=P$ and
$d^{n,n+1}=d_2$ for every $n\in\mathbb Z$; it has no input support bound.

Source: derived here. -/
def doubleComplex : CochainComplex C ℤ :=
  CochainComplex.of (fun (_ : ℤ) => P) (fun _ => double) (fun _ => double_square)

/-- **The unbounded complex retains the original actual successor differential.**
For the original $R=\mathbb Z/4$ complex $K$ with free module $P$ in every degree,
$K.d(n,n+1)=d_2$ for every integer $n$.

Source: derived here. -/
lemma doubleComplex_d (n : ℤ) : doubleComplex.d n (n + 1) = double :=
  CochainComplex.of_d (fun (_ : ℤ) => P) (fun _ => double) n

/-- **The original predecessor differential has the same actual value.**
For the unbounded $R=\mathbb Z/4$ complex $K$ and integer $n$,
$K.d(n-1,n)=d_2$, using the proved original index equation $(n-1)+1=n$.

Source: derived here. -/
lemma doubleComplex_d_prev (n : ℤ) : doubleComplex.d (n - 1) n = double := by
  have hn : (n - 1) + 1 = n := by omega
  simpa only [hn] using doubleComplex_d (n - 1)

/-- **Every original degree of the unbounded double complex is exact.**
Fix $R=\mathbb Z/4$ and $K^n=P$, $d^{n,n+1}=d_2$. In every integer degree,
$2x=0$ has an actual primitive $x=2y$ in $R$. Hence the original native short
complex $(K^{n-1}\to K^n\to K^{n+1})$ is exact, and $K$ is exact at $n$.

Source: derived here. -/
lemma doubleComplex_exactAt (n : ℤ) : doubleComplex.ExactAt n := by
  have hi : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega)
  have hk : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by change n + 1 = n + 1; rfl)
  apply (doubleComplex.exactAt_iff' (n - 1) n (n + 1) hi hk).2
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : R, doubleComplex.d n (n + 1) x = 0 →
    ∃ y : R, doubleComplex.d (n - 1) n y = x
  rw [doubleComplex_d, doubleComplex_d_prev]
  intro x hx
  rw [double_apply] at hx
  have h : ∀ x : R, (2 : R) * x = 0 → ∃ y : R, (2 : R) * y = x := by decide
  obtain ⟨y, hy⟩ := h x hx
  exact ⟨y, by rw [double_apply]; exact hy⟩

/-- **Every projective-source native quotient of the original double complex is zero.**
For $R=\mathbb Z/4$, original unbounded exact double complex $K$, any projective
object $Q\in C$, integer $n$ and original class
$x\in H^n\operatorname{Hom}(Q[0],K)$, one has $x=0$. In particular the actual
finite projective family constantly equal to $P$ detects the exactness.

Source: derived here. -/
lemma doubleComplex_projective_quotient_zero (Q : C) [Projective Q] (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) doubleComplex n) : x = 0 :=
  projective_fromSingle_quotient_eq_zero Q (doubleComplex_exactAt n) x

end MathlibExtTest.ModFourDoubleComplexProjective
