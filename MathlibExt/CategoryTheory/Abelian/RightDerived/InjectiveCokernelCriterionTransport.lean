/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveEmbeddingComparison

/-!
# Transporting the original first-derived cokernel criterion

The earned charts compare actual maps, not only object vanishing. An epic
coefficient component on $R^1$ transfers zero-object information from its
source to its target. In the original injective-cokernel presentations this
becomes epicity of the actual quotient coefficient map. Likewise an epic
object map on $R^1$ transfers the original mapped-projection criterion.

For coefficient isomorphisms, the criterion is equivalent in both directions.
All such assertions use actual naturality squares and native cancellation.
No vanishing or epi conclusion is inserted as a construction premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- **An epic original quotient coefficient gives an epic $R^1$ coefficient.**
For injective $S_2$, epicity of $Q(\alpha)$ implies epicity of
$R^1\alpha_{S_1}$ through the earned original charts.

Source: derived here. -/
lemma rightDerivedOne_coefficient_epi_of_cokernel (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂]
    [Epi (nativeInjectiveCokernelCoefficient α S)] :
    Epi ((NatTrans.rightDerived α 1).app S.X₁) := by
  rw [rightDerivedOne_coefficient_eq_nativeCokernel α S hS]
  infer_instance

/-- **An epic $R^1$ coefficient gives an epic original quotient coefficient.**
For injective $S_2$, epicity of $R^1\alpha_{S_1}$ implies epicity of
$Q(\alpha)$ through the same earned charts.

Source: derived here. -/
lemma nativeInjectiveCokernelCoefficient_epi_of_rightDerivedOne (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂]
    [Epi ((NatTrans.rightDerived α 1).app S.X₁)] :
    Epi (nativeInjectiveCokernelCoefficient α S) := by
  rw [nativeInjectiveCokernelCoefficient_eq_rightDerivedOne α S hS]
  infer_instance

/-- **The original quotient detects epic first-derived coefficients.**
For injective $S_2$,
$\operatorname{Epi}(R^1\alpha_{S_1})\iff\operatorname{Epi}(Q(\alpha))$.

Source: derived here. -/
lemma rightDerivedOne_coefficient_epi_iff (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    Epi ((NatTrans.rightDerived α 1).app S.X₁) ↔
      Epi (nativeInjectiveCokernelCoefficient α S) := by
  constructor
  · intro h
    letI := h
    exact nativeInjectiveCokernelCoefficient_epi_of_rightDerivedOne α S hS
  · intro h
    letI := h
    exact rightDerivedOne_coefficient_epi_of_cokernel α S hS

/-- **An epic coefficient transfers the actual injective projection criterion.**
For injective $S_2$, if $Q(\alpha)$ is epic and $F(S.g)$ is epic, then
$G(S.g)$ is epic. The proof passes through the actual zero $R^1F(S_1)$.

Source: derived here. -/
lemma epi_map_of_epi_nativeCokernelCoefficient (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂]
    [Epi (nativeInjectiveCokernelCoefficient α S)] [Epi (F.map S.g)] :
    Epi (G.map S.g) := by
  have hF : IsZero ((F.rightDerived 1).obj S.X₁) :=
    (F.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS).2 inferInstance
  letI := rightDerivedOne_coefficient_epi_of_cokernel α S hS
  have hG : IsZero ((G.rightDerived 1).obj S.X₁) :=
    IsZero.of_epi_eq_zero ((NatTrans.rightDerived α 1).app S.X₁)
      (hF.eq_of_src _ _)
  exact (G.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS).1 hG

/-- **The earned chart detects zero first-derived objects on the same cokernel.**
For injective $S_2$,
$\operatorname{IsZero}(R^1F(S_1))\iff\operatorname{IsZero}(\operatorname{coker}F(S.g))$.

Source: derived here. -/
lemma rightDerivedOne_isZero_iff_nativeCokernel
    (S : ShortComplex C) (hS : S.ShortExact) [Injective S.X₂] :
    IsZero ((F.rightDerived 1).obj S.X₁) ↔ IsZero (cokernel (F.map S.g)) := by
  rw [F.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS,
    Preadditive.epi_iff_isZero_cokernel]

/-- **An epic original sequence quotient map gives an epic actual derived map.**
For injective $S_2,T_2$, epicity of $Q_F(f)$ implies epicity of $R^1F(f_1)$.

Source: derived here. -/
lemma rightDerivedOne_map_epi_of_nativeCokernel {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (f : S ⟶ T) [Epi (F.nativeInjectiveCokernelMap f)] :
    Epi ((F.rightDerived 1).map f.τ₁) := by
  rw [F.rightDerivedOne_map_eq_nativeCokernel hS hT f]
  infer_instance

/-- **An epic sequence quotient transfers the original projection criterion.**
For injective $S_2,T_2$, if $Q_F(f)$ and $F(S.g)$ are epic, then $F(T.g)$ is epic.

Source: derived here. -/
lemma epi_map_of_epi_nativeCokernelMap {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) [Injective S.X₂] [Injective T.X₂]
    (f : S ⟶ T) [Epi (F.nativeInjectiveCokernelMap f)] [Epi (F.map S.g)] :
    Epi (F.map T.g) := by
  have hS₁ : IsZero ((F.rightDerived 1).obj S.X₁) :=
    (F.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle S hS).2 inferInstance
  letI := F.rightDerivedOne_map_epi_of_nativeCokernel hS hT f
  have hT₁ : IsZero ((F.rightDerived 1).obj T.X₁) :=
    IsZero.of_epi_eq_zero ((F.rightDerived 1).map f.τ₁) (hS₁.eq_of_src _ _)
  exact (F.nativeRightDerivedOne_isZero_iff_epi_map_of_injectiveMiddle T hT).1 hT₁

end CategoryTheory.Functor
