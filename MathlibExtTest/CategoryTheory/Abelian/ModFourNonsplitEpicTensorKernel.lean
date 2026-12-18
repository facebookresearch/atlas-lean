/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowEpicSourceKernelDescent
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonexactSplitCoefficientArrows

/-!
# A genuinely nonsplit epic tensor coefficient source

The actual quotient $p:R\to R/(2)$ induces a tensor coefficient map whose
component at the free rank-one module is epic and has no section. Its native
coefficient-arrow square has identity target component. The epic-source kernel
criterion and quotient factor therefore apply without a source section, including
for the nonflat quotient tensor coefficient and every original integer complex.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourNonsplitEpicTensorKernel

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorProjectiveObstruction
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows

/-- **The actual free coefficient gives the unit tensor functor.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}_R^0$ and free $P=R$.
The functor $A=P\otimes_R-$ is the actual native left tensor coefficient.
Its right unit comparison at $P$ is the native $(\rho_P):A(P)\simeq P$.

Source: derived here. -/
def unitTensorCoefficient : C ⥤ C := MonoidalCategory.tensorLeft P

private instance : unitTensorCoefficient.Additive := by infer_instance
private instance : T.Additive := by infer_instance

/-- **The actual quotient gives a natural tensor coefficient map.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, actual reduction
$p:P\to M$, $A=P\otimes_R-$ and $T=M\otimes_R-$, the native tensor map
$\alpha:A\to T$ has component $p\otimes\mathrm{id}_X$ at each original $X$.
No section of this coefficient is supplied.

Source: derived here. -/
def quotientTensorCoefficient : unitTensorCoefficient ⟶ T := (tensoringLeft C).map p

/-- **The actual quotient tensor map is a coefficient-arrow square with identity target.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, actual $A=P\otimes_R-$,
$T=M\otimes_R-$ and $\alpha=p\otimes-$.
The native square $s:\operatorname{Arrow.mk}\alpha\to\operatorname{Arrow.mk}\mathrm{id}_T$
has $s_L=\alpha$ and $s_R=\mathrm{id}_T$. The original square equation is
$\alpha;\mathrm{id}=\alpha;\mathrm{id}$, with no chosen source section.

Source: derived here. -/
def quotientTensorSquare : Arrow.mk quotientTensorCoefficient ⟶ Arrow.mk (𝟙 T) :=
  Arrow.homMk quotientTensorCoefficient (𝟙 T) (by
    simp only [Category.comp_id, Category.id_comp])

private lemma quotient_component_unit :
    quotientTensorCoefficient.app P ≫ coefficientUnitIso.hom = (ρ_ P).hom ≫ p := by
  change (p ▷ (𝟙_ C)) ≫ (ρ_ M).hom = (ρ_ P).hom ≫ p
  exact MonoidalCategory.rightUnitor_naturality p

private instance quotient_component_epi : Epi (quotientTensorCoefficient.app P) := by
  apply (epi_comp_iff_of_isIso (quotientTensorCoefficient.app P) coefficientUnitIso.hom).1
  rw [quotient_component_unit]
  infer_instance

private lemma quotient_no_section : ¬ ∃ q : M ⟶ P, q ≫ p = 𝟙 M := by
  rintro ⟨q, hq⟩
  have h₂ : (2 : R) * q (1 : M₀) = 0 := by
    have h := q.hom.map_smul (2 : R) (1 : M₀)
    change q.hom ((2 : R) • (1 : M₀)) = (2 : R) * q (1 : M₀) at h
    have hm : (2 : R) • (1 : M₀) = 0 := by decide
    rw [hm, q.hom.map_zero] at h
    exact h.symm
  have heven : ∀ z : R, (2 : R) * z = 0 → p z = 0 := by decide
  have h₁ := congrArg (fun f : M ⟶ M => f (1 : M₀)) hq
  change p (q (1 : M₀)) = (1 : M₀) at h₁
  rw [heven _ h₂] at h₁
  exact (by decide : (1 : M₀) ≠ 0) h₁.symm

/-- **The actual epic tensor source component has no section.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, actual
$A=P\otimes_R-$, $T=M\otimes_R-$ and $\alpha=p\otimes-$, there is no
$u:T(P)\to A(P)$ with $u;\alpha_P=\mathrm{id}_{T(P)}$.
The two native right unit isomorphisms would turn such a section into a section
of $p$. Any proposed $q:M\to R$ sends $1$ to an element annihilated by $2$;
its reduction is zero, contradicting $p(q(1))=1$.

Source: derived here. -/
lemma quotient_tensor_component_no_section :
    ¬ ∃ u : T.obj P ⟶ unitTensorCoefficient.obj P,
      u ≫ quotientTensorCoefficient.app P = 𝟙 (T.obj P) := by
  rintro ⟨u, hu⟩
  apply quotient_no_section
  refine ⟨(coefficientUnitIso.inv ≫ u) ≫ (ρ_ P).hom, ?_⟩
  calc
    ((coefficientUnitIso.inv ≫ u) ≫ (ρ_ P).hom) ≫ p =
        (coefficientUnitIso.inv ≫ u) ≫ (quotientTensorCoefficient.app P ≫
          coefficientUnitIso.hom) := by
      rw [Category.assoc, ← quotient_component_unit]
    _ = coefficientUnitIso.inv ≫ (u ≫ quotientTensorCoefficient.app P) ≫
        coefficientUnitIso.hom := by simp only [Category.assoc]
    _ = 𝟙 M := by rw [hu, Category.id_comp, coefficientUnitIso.inv_hom_id]

/-- **The actual nonsplit source square has equal original coefficient readout kernels.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, actual
$A=P\otimes_R-$, nonflat $T=M\otimes_R-$, $\alpha=p\otimes-$,
original integer complex $K$ and $n\in\mathbb Z$.
Then $\ker r_{\alpha,P,K,n}=\ker r_{\mathrm{id}_T,P,K,n}$.
The actual source component is epic, the target component is the identity, and
the preceding theorem rules out a source section. Exactness and mapped-source
projectivity are absent from the kernel criterion.

Source: derived here. -/
lemma nonsplit_tensor_readout_kernels (K : CochainComplex C ℤ) (n : ℤ) :
    (coefficientHomologyReadout unitTensorCoefficient T quotientTensorCoefficient P K n).ker =
      (coefficientHomologyReadout T T (𝟙 T) P K n).ker :=
  coefficientArrow_epic_source_retracted_target_kernel_eq unitTensorCoefficient T T T
    quotientTensorCoefficient (𝟙 T) quotientTensorSquare P K n (𝟙 T)
    (by change (𝟙 T) ≫ (𝟙 T) = 𝟙 T; exact Category.id_comp (𝟙 T))

/-- **The actual nonsplit epic tensor source gives a bijective native image quotient factor.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, free $P=R$, actual
$A=P\otimes_R-$, nonflat $T=M\otimes_R-$ and $\alpha=p\otimes-$,
every original integer complex $K$ and $n\in\mathbb Z$ have a bijective
specified factor from the original quotient by $\ker r_\alpha$ to
$\operatorname{range}(r_{\mathrm{id}_T})$.
The native factor sends $[x]$ to $r_{\mathrm{id}_T}^{\mathrm{range}}(x)$;
actual epic cancellation and target identity earn the result despite the proved
absence of a source section.

Source: derived here. -/
lemma nonsplit_tensor_native_range_factor_bijective (K : CochainComplex C ℤ) (n : ℤ) :
    Function.Bijective (coefficientArrow_epic_source_range_factor unitTensorCoefficient T T T
      quotientTensorCoefficient (𝟙 T) quotientTensorSquare P K n) :=
  coefficientArrow_epic_source_range_factor_bijective unitTensorCoefficient T T T
    quotientTensorCoefficient (𝟙 T) quotientTensorSquare P K n (𝟙 T)
    (by change (𝟙 T) ≫ (𝟙 T) = 𝟙 T; exact Category.id_comp (𝟙 T))

end MathlibExtTest.ModFourNonsplitEpicTensorKernel
