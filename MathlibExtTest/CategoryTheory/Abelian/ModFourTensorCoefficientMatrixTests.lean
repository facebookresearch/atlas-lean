/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SingleClassCoefficientComparison
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientProjectiveRankDetection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorProjectiveObstructionTests

/-!
# Noncommuting tensor coefficient matrices on actual projective-source obstructions

The original mod-four double complex is exact in every integer degree. Tensoring
with the actual two-coordinate quotient module makes all mapped differentials zero.
Its two original coordinate quotient maps give nonzero projective-source classes.
Native tensor coefficient transformations for the matrices $E_{12},E_{21}$ send
these classes to the original coordinate values. Their two composition orders act
differently in every degree, and both actual matrix coefficients are noninvertible.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTensorCoefficientMatrix

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective

/-- **The actual coefficient module has two mod-two coordinates over the mod-four ring.**
Let $R=\mathbb Z/4$, $M_0=\mathbb Z/2$ with reduction action and
$V=\operatorname{ModuleCat.of}_R(M_0\times M_0)$ with the componentwise actual
quotient action. This fixes the original two-coordinate coefficient object.

Source: derived here. -/
abbrev V : C := ModuleCat.of R (M₀ × M₀)

/-- **The actual two-coordinate tensor coefficient is native tensoring.**
Let $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R$ and $V=(\mathbb Z/2)^2$
with the componentwise reduction action. Define the native additive functor
$T_V=V\otimes_R-:C\to C$.

Source: derived here. -/
abbrev tensorVectorCoefficient : C ⥤ C := MonoidalCategory.tensorLeft V

/-- **The actual two-coordinate coefficient retains the native tensor-unit comparison.**
For $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ with reduction action and
$T_V=V\otimes_R-$, the native right unitor gives $\rho_V:T_V(P)\cong V$.
This is an earned original monoidal comparison, not an assumed cohomology isomorphism.

Source: derived here. -/
def vectorUnitIso : tensorVectorCoefficient.obj P ≅ V := ρ_ V

/-- **The two original free-generator quotient maps retain the actual coordinates.**
Fix $R=\mathbb Z/4$, $P=R$, $V=(\mathbb Z/2)^2$ with reduction action and the
original quotient $p:P\to\mathbb Z/2$. The first coordinate map is
$u_0(x)=(p(x),0)$ as an actual $R$-linear morphism $P\to V$.

Source: derived here. -/
def coordinateZero : P ⟶ V := ModuleCat.ofHom (p.hom.prod (0 : R →ₗ[R] M₀))

/-- **The second original quotient map is the other actual coordinate.**
For $R=\mathbb Z/4$, free $P=R$, $V=(\mathbb Z/2)^2$ and original reduction
$p:P\to\mathbb Z/2$, define $u_1(x)=(0,p(x))$ as an actual $R$-linear map.

Source: derived here. -/
def coordinateOne : P ⟶ V := ModuleCat.ofHom ((0 : R →ₗ[R] M₀).prod p.hom)

/-- **The first actual matrix coefficient is $E_{12}$.**
Fix $R=\mathbb Z/4$ and $V=(\mathbb Z/2)^2$ with reduction action.
The native $R$-linear matrix $A:V\to V$ sends $(x,y)$ to $(y,0)$.

Source: derived here. -/
def matrixA : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.snd R M₀ M₀).prod (0 : (M₀ × M₀) →ₗ[R] M₀))

/-- **The second actual matrix coefficient is $E_{21}$.**
For $R=\mathbb Z/4$ and $V=(\mathbb Z/2)^2$, the original $R$-linear
matrix $B:V\to V$ sends $(x,y)$ to $(0,x)$.

Source: derived here. -/
def matrixB : V ⟶ V :=
  ModuleCat.ofHom ((0 : (M₀ × M₀) →ₗ[R] M₀).prod (LinearMap.fst R M₀ M₀))

private lemma coordinateZero_A : coordinateZero ≫ matrixA = 0 := by ext x; rfl
private lemma coordinateZero_B : coordinateZero ≫ matrixB = coordinateOne := by ext x; rfl
private lemma coordinateOne_A : coordinateOne ≫ matrixA = coordinateZero := by ext x; rfl
private lemma coordinateOne_B : coordinateOne ≫ matrixB = 0 := by ext x; rfl

/-- **Both original coordinate quotient maps are nonzero.**
Fix $R=\mathbb Z/4$, $P=R$ and $V=(\mathbb Z/2)^2$. The actual original
coordinate map $u_0$ takes one to $(1,0)$, so $u_0\ne0$.

Source: derived here. -/
lemma coordinateZero_ne_zero : coordinateZero ≠ 0 := by
  intro h
  have e := congrArg (fun f : P ⟶ V => (f (1 : R)).1) h
  have e₁ : (1 : M₀) = 0 := by simpa only [coordinateZero, p_intCast 1] using e
  exact (by decide : (1 : M₀) ≠ 0) e₁

/-- **The original second coordinate quotient map is nonzero.**
For $R=\mathbb Z/4$, free generator $P=R$ and $V=(\mathbb Z/2)^2$, the
actual map $u_1$ takes one to $(0,1)$, hence $u_1\ne0$.

Source: derived here. -/
lemma coordinateOne_ne_zero : coordinateOne ≠ 0 := by
  intro h
  have e := congrArg (fun f : P ⟶ V => (f (1 : R)).2) h
  have e₁ : (1 : M₀) = 0 := by simpa only [coordinateOne, p_intCast 1] using e
  exact (by decide : (1 : M₀) ≠ 0) e₁

/-- **The actual matrix $E_{12}$ is noninvertible on the two-coordinate quotient module.**
Fix $V=(\mathbb Z/2)^2$ over $R=\mathbb Z/4$. The original matrix
$A(x,y)=(y,0)$ kills the nonzero vector $(1,0)$, so it is not an isomorphism.

Source: derived here. -/
lemma matrixA_not_isIso : ¬ IsIso matrixA := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective matrixA).1 (inferInstance : Mono matrixA)
  have e : ((1 : M₀), (0 : M₀)) = (0 : M₀ × M₀) :=
    hi (by rfl : matrixA ((1 : M₀), (0 : M₀)) = matrixA (0 : M₀ × M₀))
  exact (by decide : ((1 : M₀), (0 : M₀)) ≠ (0 : M₀ × M₀)) e

/-- **The actual matrix $E_{21}$ is also noninvertible.**
For $V=(\mathbb Z/2)^2$ over $R=\mathbb Z/4$, the original matrix
$B(x,y)=(0,x)$ kills the nonzero vector $(0,1)$ and is not an isomorphism.

Source: derived here. -/
lemma matrixB_not_isIso : ¬ IsIso matrixB := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective matrixB).1 (inferInstance : Mono matrixB)
  have e : ((0 : M₀), (1 : M₀)) = (0 : M₀ × M₀) :=
    hi (by rfl : matrixB ((0 : M₀), (1 : M₀)) = matrixB (0 : M₀ × M₀))
  exact (by decide : ((0 : M₀), (1 : M₀)) ≠ (0 : M₀ × M₀)) e

private lemma vector_two_identity_zero : (2 : ℤ) • 𝟙 V = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • x = (0 : M₀ × M₀)
  exact (by decide : ∀ x : M₀ × M₀, (2 : ℤ) • x = 0) x

private lemma vector_tensor_double_zero : tensorVectorCoefficient.map double = 0 := by
  rw [double, Functor.map_zsmul, Functor.map_id]
  apply (cancel_mono vectorUnitIso.hom).1
  rw [Preadditive.zsmul_comp, Category.id_comp, zero_comp]
  calc
    (2 : ℤ) • vectorUnitIso.hom = vectorUnitIso.hom ≫ ((2 : ℤ) • 𝟙 V) := by
      simp only [Preadditive.comp_zsmul, Category.comp_id]
    _ = 0 := by rw [vector_two_identity_zero, comp_zero]

/-- **The original exact unbounded complex is mapped by the actual vector coefficient.**
Let $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with reduction action and
$T_V=V\otimes_R-$. For the original integer complex $K^n=R$,
$d^{n,n+1}=2$, the actual mapped complex is $T_VK$.
Its differentials are zero by the original integer-two annihilator of $V$.

Source: derived here. -/
abbrev vectorComplex : CochainComplex C ℤ :=
  (tensorVectorCoefficient.mapHomologicalComplex (.up ℤ)).obj doubleComplex

private lemma vectorComplex_d (n : ℤ) : vectorComplex.d n (n + 1) = 0 := by
  change tensorVectorCoefficient.map (doubleComplex.d n (n + 1)) = 0
  rw [doubleComplex_d, vector_tensor_double_zero]

private lemma vectorComplex_d_prev (n : ℤ) : vectorComplex.d (n - 1) n = 0 := by
  change tensorVectorCoefficient.map (doubleComplex.d (n - 1) n) = 0
  rw [doubleComplex_d_prev, vector_tensor_double_zero]

private lemma vectorUnit_coefficient {Q : C} (f : Q ⟶ V) (w : V ⟶ V) :
    (f ≫ vectorUnitIso.inv) ≫ ((tensoringLeft C).map w).app P =
      (f ≫ w) ≫ vectorUnitIso.inv := by
  change (f ≫ (ρ_ V).inv) ≫ (w ▷ (𝟙_ C)) = (f ≫ w) ≫ (ρ_ V).inv
  rw [Category.assoc, ← rightUnitor_inv_naturality w, ← Category.assoc]

private lemma vectorUnit_coefficient_forward (w : V ⟶ V) :
    ((tensoringLeft C).map w).app P ≫ vectorUnitIso.hom = vectorUnitIso.hom ≫ w := by
  have h := vectorUnit_coefficient vectorUnitIso.hom w
  simp only [Iso.hom_inv_id, Category.id_comp] at h
  have e := congrArg (fun f : tensorVectorCoefficient.obj P ⟶ tensorVectorCoefficient.obj P =>
    f ≫ vectorUnitIso.hom) h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using e

/-- **The original matrices give actual native tensor coefficient transformations.**
Fix $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$, $T_V=V\otimes_R-$ and the original
matrix $A=E_{12}$. Native tensoring gives $\tau_A:T_V\to T_V$ with actual
component $\tau_{A,X}=A\otimes\mathrm{id}_X$.

Source: derived here. -/
def coefficientA : tensorVectorCoefficient ⟶ tensorVectorCoefficient :=
  (tensoringLeft C).map matrixA

/-- **The second original matrix gives its own actual tensor coefficient.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$, $T_V=V\otimes_R-$ and
$B=E_{21}$, native tensoring gives $\tau_B:T_V\to T_V$ with
$\tau_{B,X}=B\otimes\mathrm{id}_X$.

Source: derived here. -/
def coefficientB : tensorVectorCoefficient ⟶ tensorVectorCoefficient :=
  (tensoringLeft C).map matrixB

/-- **The first original coordinate gives an actual class in every mapped integer degree.**
Let $K$ be the exact unbounded double complex over $R=\mathbb Z/4$,
$T_V=V\otimes_R-$ with $V=(\mathbb Z/2)^2$, and native unitor $\rho_V$.
For $n\in\mathbb Z$, the original cycle $u_0;\rho_V^{-1}:P\to(T_VK)^n$
defines the native class $x_n$ because the actual outgoing differential is zero.

Source: derived here. -/
def coordinateClassZero (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n :=
  .mk (Cocycle.fromSingleMk (K := vectorComplex) (coordinateZero ≫ vectorUnitIso.inv)
    (zero_add n) (n + 1) rfl (by rw [vectorComplex_d, comp_zero]))

/-- **The second actual coordinate gives the other original quotient class.**
For the same $R=\mathbb Z/4$ complex $K$, $V=(\mathbb Z/2)^2$ and $T_V$,
$y_n$ is the native class of the original cycle $u_1;\rho_V^{-1}$ in degree
$n\in\mathbb Z$, with actual zero outgoing differential.

Source: derived here. -/
def coordinateClassOne (n : ℤ) :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n :=
  .mk (Cocycle.fromSingleMk (K := vectorComplex) (coordinateOne ≫ vectorUnitIso.inv)
    (zero_add n) (n + 1) rfl (by rw [vectorComplex_d, comp_zero]))

/-- **The first original coordinate class is nonzero in every integer degree.**
Fix $R=\mathbb Z/4$, original exact double complex $K$, coefficient
$T_V=V\otimes_R-$ for $V=(\mathbb Z/2)^2$, and $n\in\mathbb Z$.
The incoming differential of $T_VK$ is zero, and $u_0;\rho_V^{-1}\ne0$.
Therefore the original quotient class $x_n$ is nonzero.

Source: derived here. -/
lemma coordinateClassZero_ne_zero (n : ℤ) : coordinateClassZero n ≠ 0 := by
  intro h
  dsimp only [coordinateClassZero] at h
  have hf : coordinateZero ≫ vectorUnitIso.inv = 0 :=
    (fromSingleClass_eq_zero_iff_of_zero_incoming _ _ (vectorComplex_d_prev n)).1 h
  apply coordinateZero_ne_zero
  apply (cancel_mono vectorUnitIso.inv).1
  rw [hf, zero_comp]

/-- **The other original coordinate class is nonzero in every integer degree.**
For the actual $R=\mathbb Z/4$ mapped double complex $T_VK$,
$u_1;\rho_V^{-1}$ is nonzero and the incoming differential is zero.
Thus its original native class $y_n$ is nonzero for every $n\in\mathbb Z$.

Source: derived here. -/
lemma coordinateClassOne_ne_zero (n : ℤ) : coordinateClassOne n ≠ 0 := by
  intro h
  dsimp only [coordinateClassOne] at h
  have hf : coordinateOne ≫ vectorUnitIso.inv = 0 :=
    (fromSingleClass_eq_zero_iff_of_zero_incoming _ _ (vectorComplex_d_prev n)).1 h
  apply coordinateOne_ne_zero
  apply (cancel_mono vectorUnitIso.inv).1
  rw [hf, zero_comp]

/-- **The original $E_{12}$ coefficient kills the first coordinate obstruction class.**
Fix the actual $R=\mathbb Z/4$ complex $K$, $V=(\mathbb Z/2)^2$,
$T_V$, $\tau_A$ from $A=E_{12}$ and integer $n$. The actual quotient action
is $(\tau_{A,K})_*x_n=0$, as the original coordinate equation $u_0;A=0$.

Source: derived here. -/
lemma coefficientA_classZero (n : ℤ) :
    CohomologyClass.postcompAddHom ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex)
      (coordinateClassZero n) = 0 := by
  dsimp only [coordinateClassZero]
  apply (coefficient_fromSingleClass_eq_zero_iff coefficientA _ _
    (vectorComplex_d_prev n)).2
  change (coordinateZero ≫ vectorUnitIso.inv) ≫ ((tensoringLeft C).map matrixA).app P = 0
  rw [vectorUnit_coefficient, coordinateZero_A, zero_comp]

/-- **The original $E_{21}$ coefficient sends the first coordinate class to the second.**
For the actual $R=\mathbb Z/4$ mapped complex $T_VK$ and integer $n$,
$\tau_B$ induced by $B=E_{21}$ satisfies $(\tau_{B,K})_*x_n=y_n$,
retaining the original unit comparison and coordinate equation $u_0;B=u_1$.

Source: derived here. -/
lemma coefficientB_classZero (n : ℤ) :
    CohomologyClass.postcompAddHom ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex)
      (coordinateClassZero n) = coordinateClassOne n := by
  dsimp only [coordinateClassZero, coordinateClassOne]
  rw [coefficient_fromSingleClass]
  apply (fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ (vectorComplex_d_prev n)).2
  change (coordinateZero ≫ vectorUnitIso.inv) ≫ ((tensoringLeft C).map matrixB).app P =
    coordinateOne ≫ vectorUnitIso.inv
  rw [vectorUnit_coefficient, coordinateZero_B]

/-- **The original $E_{12}$ coefficient sends the second class back to the first.**
For $R=\mathbb Z/4$, actual mapped complex $T_VK$ and integer $n$,
the original $A=E_{12}$ coefficient satisfies $(\tau_{A,K})_*y_n=x_n$
by the coordinate equation $u_1;A=u_0$ and native unit naturality.

Source: derived here. -/
lemma coefficientA_classOne (n : ℤ) :
    CohomologyClass.postcompAddHom ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex)
      (coordinateClassOne n) = coordinateClassZero n := by
  dsimp only [coordinateClassZero, coordinateClassOne]
  rw [coefficient_fromSingleClass]
  apply (fromSingleClass_eq_iff_of_zero_incoming _ _ _ _ (vectorComplex_d_prev n)).2
  change (coordinateOne ≫ vectorUnitIso.inv) ≫ ((tensoringLeft C).map matrixA).app P =
    coordinateZero ≫ vectorUnitIso.inv
  rw [vectorUnit_coefficient, coordinateOne_A]

/-- **The original $E_{21}$ coefficient kills the second coordinate class.**
For the actual $R=\mathbb Z/4$ complex $T_VK$, coefficient from $B=E_{21}$
and integer $n$, the original coordinate equation $u_1;B=0$ yields
$(\tau_{B,K})_*y_n=0$ in the native quotient.

Source: derived here. -/
lemma coefficientB_classOne (n : ℤ) :
    CohomologyClass.postcompAddHom ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex)
      (coordinateClassOne n) = 0 := by
  dsimp only [coordinateClassOne]
  apply (coefficient_fromSingleClass_eq_zero_iff coefficientB _ _
    (vectorComplex_d_prev n)).2
  change (coordinateOne ≫ vectorUnitIso.inv) ≫ ((tensoringLeft C).map matrixB).app P = 0
  rw [vectorUnit_coefficient, coordinateOne_B, zero_comp]

/-- **The two original noninvertible tensor coefficient matrices act noncommutatively.**
Fix $R=\mathbb Z/4$, actual unbounded complex $T_VK$, $V=(\mathbb Z/2)^2$
and coefficients $\tau_A,\tau_B$ from the original matrices $E_{12},E_{21}$.
For every $n\in\mathbb Z$, applying $A$ then $B$ to $x_n$ gives zero, while
applying $B$ then $A$ gives the nonzero original class $x_n$.
Thus the two composition orders are different on the native cohomology quotient.

Source: derived here. -/
lemma coefficient_actions_noncommute (n : ℤ) :
    CohomologyClass.postcompAddHom ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex)
        (CohomologyClass.postcompAddHom
          ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex)
            (coordinateClassZero n)) ≠
      CohomologyClass.postcompAddHom
        ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex)
        (CohomologyClass.postcompAddHom
          ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex)
            (coordinateClassZero n)) := by
  intro h
  rw [coefficientA_classZero, map_zero, coefficientB_classZero, coefficientA_classOne] at h
  exact coordinateClassZero_ne_zero n h.symm

/-- **The first actual matrix has a missing second coordinate in its range.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ and $A(x,y)=(y,0)$,
the original vector $(0,1)$ is not in the image of $A$, so $A$ is not epi.

Source: derived here. -/
lemma matrixA_not_epi : ¬ Epi matrixA := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective matrixA).1 h
    ((0 : M₀), (1 : M₀))
  have e : (0 : M₀) = 1 := congrArg Prod.snd hx
  exact (by decide : (0 : M₀) ≠ 1) e

/-- **The second original matrix has a missing first coordinate in its range.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ and $B(x,y)=(0,x)$,
the actual vector $(1,0)$ is not in the image, hence $B$ is not epi.

Source: derived here. -/
lemma matrixB_not_epi : ¬ Epi matrixB := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective matrixB).1 h
    ((1 : M₀), (0 : M₀))
  have e : (0 : M₀) = 1 := congrArg Prod.fst hx
  exact (by decide : (0 : M₀) ≠ 1) e

private lemma coefficientA_component_not_epi : ¬ Epi (coefficientA.app P) := by
  intro h
  letI := h
  have he : Epi (vectorUnitIso.hom ≫ matrixA) := by
    rw [← vectorUnit_coefficient_forward matrixA]
    infer_instance
  exact matrixA_not_epi ((epi_comp_iff_of_epi vectorUnitIso.hom matrixA).1 he)

private lemma coefficientB_component_not_epi : ¬ Epi (coefficientB.app P) := by
  intro h
  letI := h
  have he : Epi (vectorUnitIso.hom ≫ matrixB) := by
    rw [← vectorUnit_coefficient_forward matrixB]
    infer_instance
  exact matrixB_not_epi ((epi_comp_iff_of_epi vectorUnitIso.hom matrixB).1 he)

/-- **The first original coefficient map has a genuine nonzero quotient kernel class.**
Fix $R=\mathbb Z/4$, actual unbounded mapped complex $T_VK$ and
$A=E_{12}$. For every integer $n$, $(\tau_{A,K})_*$ kills the actual nonzero
class $x_n$, so this native cohomology quotient map is not injective.

Source: derived here. -/
lemma coefficientA_quotient_not_injective (n : ℤ) :
    ¬ Function.Injective (CohomologyClass.postcompAddHom
      ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex) :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n →
          CohomologyClass _ _ n) := by
  intro h
  apply coordinateClassZero_ne_zero n
  apply h
  rw [coefficientA_classZero, map_zero]

/-- **The second actual coefficient map also has a nonzero original kernel class.**
For the $R=\mathbb Z/4$ mapped complex $T_VK$, $B=E_{21}$ kills the actual
nonzero class $y_n$ in every integer degree. Thus $(\tau_{B,K})_*$ is not injective.

Source: derived here. -/
lemma coefficientB_quotient_not_injective (n : ℤ) :
    ¬ Function.Injective (CohomologyClass.postcompAddHom
      ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex) :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n →
          CohomologyClass _ _ n) := by
  intro h
  apply coordinateClassOne_ne_zero n
  apply h
  rw [coefficientB_classOne, map_zero]

/-- **Finite projective-generator quotient tests detect the actual first coefficient range defect.**
Fix $R=\mathbb Z/4$, native free generator $P=R$, actual mapped complex $T_VK$
and $A=E_{12}$. The actual tensor-unit coefficient has a missing second coordinate,
and the one-element separating projective family therefore proves that
$(\tau_{A,K})_*$ is not surjective on the original native quotient in every degree.

Source: derived here. -/
lemma coefficientA_quotient_not_surjective (n : ℤ) :
    ¬ Function.Surjective (CohomologyClass.postcompAddHom
      ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex) :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n →
          CohomologyClass _ _ n) := by
  intro h
  apply coefficientA_component_not_epi
  exact (coefficient_epi_iff_projective_quotients_surjective coefficientA
    (fun (_ : Fin 1) => P) finiteProjectiveFamily_separating
      (vectorComplex_d n) (vectorComplex_d_prev n) (vectorComplex_d n)).2 (fun _ => h)

/-- **The same finite projective family detects the second original coefficient range defect.**
For $R=\mathbb Z/4$, free generator $P=R$, actual mapped complex $T_VK$
and $B=E_{21}$, the native coefficient has a missing first coordinate.
Its quotient map $(\tau_{B,K})_*$ is therefore not surjective for any integer degree,
by the earned projective-source coefficient epi criterion.

Source: derived here. -/
lemma coefficientB_quotient_not_surjective (n : ℤ) :
    ¬ Function.Surjective (CohomologyClass.postcompAddHom
      ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex) :
        CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) vectorComplex n →
          CohomologyClass _ _ n) := by
  intro h
  apply coefficientB_component_not_epi
  exact (coefficient_epi_iff_projective_quotients_surjective coefficientB
    (fun (_ : Fin 1) => P) finiteProjectiveFamily_separating
      (vectorComplex_d n) (vectorComplex_d_prev n) (vectorComplex_d n)).2 (fun _ => h)

/-- **The original vector obstruction is outside
the canonical exact-source coefficient test image.**
Fix $R=\mathbb Z/4$, original exact unbounded double complex $K$, free projective
generator $P=R$, $V=(\mathbb Z/2)^2$ and $T_V=V\otimes_R-$.
For each $n\in\mathbb Z$, the actual nonzero class $x_n$ is outside the image of
$x\mapsto (u_0;\rho_V^{-1})[0]^*((\chi_P^{-1})^*H^n_{T_V}x)$.
Hence this original canonical coefficient test is not surjective; no output
comparison or projectivity of the mapped generator is assumed.

Source: derived here. -/
lemma vectorCoefficient_test_not_surjective (n : ℤ) :
    ¬ Function.Surjective (fun x :
      CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) doubleComplex n =>
        CohomologyClass.precompAddHom
          ((CochainComplex.singleFunctor C 0).map (coordinateZero ≫ vectorUnitIso.inv))
          (CohomologyClass.precompAddHom
            ((tensorVectorCoefficient.mapCochainComplexSingleFunctor 0).inv.app P)
              (CohomologyClass.mapFunctorAddHom tensorVectorCoefficient x))) :=
  projective_coefficient_test_not_surjective tensorVectorCoefficient P P
    (coordinateZero ≫ vectorUnitIso.inv) (doubleComplex_exactAt n)
      (coordinateClassZero n) (coordinateClassZero_ne_zero n)

end MathlibExtTest.ModFourTensorCoefficientMatrix
