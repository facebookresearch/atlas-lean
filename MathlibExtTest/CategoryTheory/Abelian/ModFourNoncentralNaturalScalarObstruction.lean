/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientNaturalSourceRepresentations
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSingleHomologyCoefficientTests

/-!
# Noncentral matrices obstruct actual natural coefficient scalar lifts

The original mod-four quotient vector module is nonprojective. Its two actual
off-diagonal matrices do not commute. Even for the native identity coefficient,
faithful target and epic coefficient component, one of these original matrices
cannot be the component of a natural coefficient-arrow endomorphism. Therefore
its original endomorphism-ring representation has no family of such natural lifts.
This makes the scalar-lift condition substantive and avoids manufacturing it from
fullness or projectivity assumptions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNoncentralNaturalScalarObstruction

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient

/-- **The actual original quotient-vector source is nonprojective.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}_R$, $P=R$ and
$V=(\mathbb Z/2)^2$ with reduction action. The published nonprojective object
$T_VP$ is natively isomorphic to $V$ by the tensor right unitor, so $V$ itself
is not projective. No projectivity of this original source is assumed below.

Source: derived here. -/
lemma original_vector_not_projective : ¬ Projective V := by
  intro h
  exact tensor_image_not_projective
    (Projective.of_iso vectorUnitIso.symm h)

/-- **The two actual original off-diagonal matrices do not commute.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with the quotient action, the native
$A=E_{12}$ sends $(x,y)$ to $(y,0)$ and $B=E_{21}$ sends it to $(0,x)$.
Their categorical orders differ: $A;B\ne B;A$. Evaluation at $(1,0)$ gives
the actual values $(0,0)$ and $(1,0)$ respectively.

Source: derived here. -/
lemma original_matrix_orders_ne : matrixA ≫ matrixB ≠ matrixB ≫ matrixA := by
  intro h
  have hv := congrArg (fun f : V ⟶ V => f ((1 : M₀), (0 : M₀))) h
  change (0 : M₀ × M₀) = ((1 : M₀), (0 : M₀)) at hv
  exact (by decide : (0 : M₀) ≠ 1) (congrArg Prod.fst hv)

/-- **The actual noncentral original matrix has no natural coefficient-arrow lift.**
Fix $R=\mathbb Z/4$, nonprojective $V=(\mathbb Z/2)^2$ with quotient action,
and native identity functors $\Phi=\Psi=\mathrm{id}_C$ with identity coefficient
$\tau$. There is no $a\in\operatorname{End}(\operatorname{Arrow.mk}\tau)$
with $(a_L)_V=A=E_{12}$. Such a component would be central among original
endomorphisms of $V$ by actual coefficient endpoint reflection, contradicting
$A;B\ne B;A$. No projective source or mapped-projectivity premise is used.

Source: derived here. -/
lemma matrixA_has_no_natural_coefficient_lift :
    ¬ ∃ a : End (Arrow.mk (𝟙 (𝟭 C))), a.asHom.left.app V = matrixA := by
  rintro ⟨a, ha⟩
  apply original_matrix_orders_ne
  exact coefficientArrowEnd_original_source_central (𝟭 C) (𝟭 C) (𝟙 (𝟭 C))
    V a matrixA ha matrixB

/-- **The actual full original endomorphism representation has no family of natural lifts.**
For $R=\mathbb Z/4$, $V=(\mathbb Z/2)^2$ with quotient action and
$S=\operatorname{End}(V)$, take the original representation
$\rho:S\to\operatorname{End}(V)$ to be the identity ring homomorphism.
For native identity coefficient $\tau:\mathrm{id}_C\to\mathrm{id}_C$, no family
$a:S\to\operatorname{End}(\operatorname{Arrow.mk}\tau)$ can satisfy
$(a(s)_L)_V=\rho(s)$ for all $s$. Its value on the actual $E_{12}$ would give
the impossible preceding natural component lift.

Source: derived here. -/
lemma original_end_representation_has_no_natural_lift_family :
    ¬ ∃ a : End V → End (Arrow.mk (𝟙 (𝟭 C))),
      ∀ s : End V, (a s).asHom.left.app V = s.asHom := by
  rintro ⟨a, ha⟩
  exact matrixA_has_no_natural_coefficient_lift ⟨a (End.of matrixA), ha (End.of matrixA)⟩

end MathlibExtTest.ModFourNoncentralNaturalScalarObstruction
