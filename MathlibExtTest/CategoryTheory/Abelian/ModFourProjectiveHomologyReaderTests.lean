/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyMapDetection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorCoefficientMatrixTests

/-!
# Actual native homology of the nonflat mod-four tensor coefficient

The original exact integer complex has free rank-one terms and differential two.
Its published two-coordinate tensor coefficient has nonzero original cohomology
classes in every degree. The canonical projective reader sends these actual
classes to nonzero morphisms into native homology. The original matrix coefficients
act on those morphisms in the computed coordinate order, giving noncommuting,
nonmonic and nonepic homology maps without a chosen homology model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourProjectiveHomologyReader

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorCoefficientMatrix

local notation "a" =>
  (coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex
local notation "b" =>
  (coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex

/-- **The first published tensor coordinate gives an actual native homology morphism.**
Fix $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, the original exact complex $K^n=R,d=2$ and $n\in\mathbb Z$.
For its original coordinate class $x_n=[(p,0);\rho_V^{-1}]$, define
$h_{0,n}=\rho_{P,T_VK,n}(x_n):P\to H^n(T_VK)$, using the canonical reader.
Here $p:R\to\mathbb Z/2$ is reduction and $\rho_V:T_V(P)\cong V$ the native unitor.

Source: derived here. -/
def homologyCoordinateZero (n : ℤ) : P ⟶ vectorComplex.homology n :=
  projectiveHomologyReader P vectorComplex n (coordinateClassZero n)

/-- **The second original coordinate gives the other native homology morphism.**
For $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$, the reduction action,
$T_V=V\otimes_R-$ and the original integer complex $K^n=R,d=2$, fix $n\in\mathbb Z$.
With $p:R\to\mathbb Z/2$ reduction and native unitor $\rho_V$, the original
$y_n=[(0,p);\rho_V^{-1}]$ gives $h_{1,n}=\rho_{P,T_VK,n}(y_n):P\to H^n(T_VK)$.

Source: derived here. -/
def homologyCoordinateOne (n : ℤ) : P ⟶ vectorComplex.homology n :=
  projectiveHomologyReader P vectorComplex n (coordinateClassOne n)

/-- **The first actual coordinate is nonzero in native homology in every integer degree.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, $K^n=R,d=2$ and $n\in\mathbb Z$.
For the original class $x_n=[(p,0);\rho_V^{-1}]$, the canonical reader gives
$h_{0,n}:P\to H^n(T_VK)$ with $h_{0,n}\ne0$; projectivity of $P$ is native.

Source: derived here. -/
lemma homologyCoordinateZero_ne_zero (n : ℤ) : homologyCoordinateZero n ≠ 0 := by
  intro h
  apply coordinateClassZero_ne_zero n
  apply (projectiveHomologyReader P vectorComplex n).injective
  simpa only [homologyCoordinateZero, map_zero] using h

/-- **The second actual coordinate is also nonzero in every integer degree.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, $K^n=R,d=2$ and $n\in\mathbb Z$, the reader of
$y_n=[(0,p);\rho_V^{-1}]$ is the nonzero morphism $h_{1,n}:P\to H^n(T_VK)$.
The nonzero claim uses the original class and the additive canonical reader.

Source: derived here. -/
lemma homologyCoordinateOne_ne_zero (n : ℤ) : homologyCoordinateOne n ≠ 0 := by
  intro h
  apply coordinateClassOne_ne_zero n
  apply (projectiveHomologyReader P vectorComplex n).injective
  simpa only [homologyCoordinateOne, map_zero] using h

/-- **The original $E_{12}$ coefficient annihilates the first native homology coordinate.**
Fix $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, original $K^n=R,d=2$ and $n\in\mathbb Z$.
The coefficient $E_{12}(x,y)=(y,0)$ gives the actual complex map $a:T_VK\to T_VK$.
Its native homology map satisfies $h_{0,n};H^n(a)=0$.

Source: derived here. -/
lemma homologyMapA_coordinateZero (n : ℤ) :
    homologyCoordinateZero n ≫ HomologicalComplex.homologyMap a n = 0 := by
  have h := congrArg (projectiveHomologyReader P vectorComplex n) (coefficientA_classZero n)
  simpa only [projectiveHomologyReader_complex_naturality, homologyCoordinateZero, map_zero]
    using h

/-- **The original $E_{21}$ coefficient sends the first homology coordinate to the second.**
For $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, $K^n=R,d=2$ and $n\in\mathbb Z$, the original coefficient
$E_{21}(x,y)=(0,x)$ gives $b:T_VK\to T_VK$ and
$h_{0,n};H^n(b)=h_{1,n}$ in the actual native homology object.

Source: derived here. -/
lemma homologyMapB_coordinateZero (n : ℤ) :
    homologyCoordinateZero n ≫ HomologicalComplex.homologyMap b n = homologyCoordinateOne n := by
  have h := congrArg (projectiveHomologyReader P vectorComplex n) (coefficientB_classZero n)
  simpa only [projectiveHomologyReader_complex_naturality,
    homologyCoordinateZero, homologyCoordinateOne] using h

/-- **The original $E_{12}$ coefficient sends the second homology coordinate to the first.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $T_V=V\otimes_R-$,
original $K^n=R,d=2$ and $n\in\mathbb Z$, let $a:T_VK\to T_VK$
be the original coefficient of $E_{12}(x,y)=(y,0)$.
Then $h_{1,n};H^n(a)=h_{0,n}$ for the two actual canonical-reader coordinates.

Source: derived here. -/
lemma homologyMapA_coordinateOne (n : ℤ) :
    homologyCoordinateOne n ≫ HomologicalComplex.homologyMap a n = homologyCoordinateZero n := by
  have h := congrArg (projectiveHomologyReader P vectorComplex n) (coefficientA_classOne n)
  simpa only [projectiveHomologyReader_complex_naturality,
    homologyCoordinateZero, homologyCoordinateOne] using h

/-- **The original $E_{21}$ coefficient annihilates the second native homology coordinate.**
For $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, original $K^n=R,d=2$ and $n\in\mathbb Z$,
let $b:T_VK\to T_VK$ be induced by $E_{21}(x,y)=(0,x)$.
Then $h_{1,n};H^n(b)=0$ in native homology.

Source: derived here. -/
lemma homologyMapB_coordinateOne (n : ℤ) :
    homologyCoordinateOne n ≫ HomologicalComplex.homologyMap b n = 0 := by
  have h := congrArg (projectiveHomologyReader P vectorComplex n) (coefficientB_classOne n)
  simpa only [projectiveHomologyReader_complex_naturality, homologyCoordinateOne, map_zero]
    using h

/-- **The two original coefficient orders give different native homology endomorphisms.**
Fix $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with reduction action,
$T_V=V\otimes_R-$, original $K^n=R,d=2$ and $n\in\mathbb Z$.
For $a,b:T_VK\to T_VK$ induced by $E_{12},E_{21}$, respectively,
$H^n(a);H^n(b)\ne H^n(b);H^n(a)$, detected by the nonzero $h_{0,n}$.

Source: derived here. -/
lemma homology_matrix_actions_noncommute (n : ℤ) :
    HomologicalComplex.homologyMap a n ≫ HomologicalComplex.homologyMap b n ≠
      HomologicalComplex.homologyMap b n ≫ HomologicalComplex.homologyMap a n := by
  intro h
  have he := congrArg (fun f => homologyCoordinateZero n ≫ f) h
  simp only [← Category.assoc, homologyMapA_coordinateZero, homologyMapB_coordinateZero,
    homologyMapA_coordinateOne, zero_comp] at he
  exact homologyCoordinateZero_ne_zero n he.symm

/-- **The actual $E_{12}$ homology map has a nonzero native kernel witness in every degree.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $T_V=V\otimes_R-$,
$K^n=R,d=2$ and $n\in\mathbb Z$, the original $E_{12}$ coefficient gives $a$.
The nonzero $h_{0,n}$ satisfies $h_{0,n};H^n(a)=0$, so $H^n(a)$ is not mono.

Source: derived here. -/
lemma homologyMapA_not_mono (n : ℤ) : ¬ Mono (HomologicalComplex.homologyMap a n) := by
  intro h
  letI := h
  apply homologyCoordinateZero_ne_zero n
  apply (cancel_mono (HomologicalComplex.homologyMap a n)).1
  rw [homologyMapA_coordinateZero, zero_comp]

/-- **The actual $E_{21}$ homology map also has a nonzero native kernel witness.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$, $T_V=V\otimes_R-$,
$K^n=R,d=2$ and $n\in\mathbb Z$, the original $E_{21}$ coefficient gives $b$.
Its actual nonzero $h_{1,n}$ is annihilated, hence $H^n(b)$ is not mono.

Source: derived here. -/
lemma homologyMapB_not_mono (n : ℤ) : ¬ Mono (HomologicalComplex.homologyMap b n) := by
  intro h
  letI := h
  apply homologyCoordinateOne_ne_zero n
  apply (cancel_mono (HomologicalComplex.homologyMap b n)).1
  rw [homologyMapB_coordinateOne, zero_comp]

/-- **The actual $E_{12}$ homology map fails epi through the general projective
quotient criterion.**
Fix $R=\mathbb Z/4$, free separating projective $P=R$, $V=(\mathbb Z/2)^2$,
$T_V=V\otimes_R-$, $K^n=R,d=2$ and $n\in\mathbb Z$.
For the original $E_{12}$ coefficient map $a$, the published nonsurjective
projective-source quotient map forces the native $H^n(a)$ not to be epi.

Source: derived here. -/
lemma homologyMapA_not_epi (n : ℤ) : ¬ Epi (HomologicalComplex.homologyMap a n) := by
  intro h
  apply coefficientA_quotient_not_surjective n
  exact (homologyMap_epi_iff_projective_quotients_surjective (n := n) a
    (fun (_ : Fin 1) => P) finiteProjectiveFamily_separating).1 h 0

/-- **The actual $E_{21}$ homology map fails epi through the same general criterion.**
For $R=\mathbb Z/4$, free separating projective $P=R$, $V=(\mathbb Z/2)^2$,
$T_V=V\otimes_R-$, original $K^n=R,d=2$ and $n\in\mathbb Z$, the published
$E_{21}$ quotient action is not surjective. Therefore its original complex map $b$
has a nonepic native homology map $H^n(b)$.

Source: derived here. -/
lemma homologyMapB_not_epi (n : ℤ) : ¬ Epi (HomologicalComplex.homologyMap b n) := by
  intro h
  apply coefficientB_quotient_not_surjective n
  exact (homologyMap_epi_iff_projective_quotients_surjective (n := n) b
    (fun (_ : Fin 1) => P) finiteProjectiveFamily_separating).1 h 0

end MathlibExtTest.ModFourProjectiveHomologyReader
