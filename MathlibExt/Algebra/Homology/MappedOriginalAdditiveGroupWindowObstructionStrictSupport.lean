/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalOriginalHorizontalLowerImageKernelBonds
public import MathlibExt.Algebra.Homology.BoundedTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.ProductTotalWindowDerivedLimitObstruction
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialExactModuleReaderLimitTransfer
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# The original mapped additive-group windows have zero first-limit obstruction

Let $M$ be the given opposite-category integer double complex, with explicit
zero cells below horizontal degree $a$ and in negative resolution degree.
For an additive functor $F:C\to\operatorname{AddCommGrpCat}$, let
$M_F=F^{\mathrm{op}}M$ be its original mapped bicomplex. The original
image-lift kernel $E_F$ has invertible bonds after the actual support cutoff.

Use the native equivalence between additive groups and $ℤ$-modules as an
exact reader. Its actual limit comparison reflects the module-limit epimorphism
back to the original additive-group diagram. The shared injective-cokernel
criterion therefore gives $R^1\!\lim E_F=0$ in additive groups. The original
connecting obstruction is zero and its coherent-image lift map is epic.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uA

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (F : C ⥤ AddCommGrpCat.{uA}) [F.Additive]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  (hneg : ∀ j q : ℤ, q < 0 → IsZero ((M.X j).X q))
  (a : ℤ) (hbelow : ∀ j q : ℤ, j < a → IsZero ((M.X j).X q))
  [HasInjectiveResolutions (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [EnoughInjectives (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory (OrderDual ℕ ⥤ AddCommGrpCat.{uA})]
  [HasDerivedCategory AddCommGrpCat.{uA}]

local notation "MF" => mappedOriginalBicomplex F M
local notation "hnF" => mappedOriginalBicomplex_negative F M hneg
local notation "hbF" => mappedOriginalBicomplex_below F M a hbelow
local instance originalAdditiveGroupMappedTotal_exists : MF.HasTotal (.down ℤ) :=
  productTotalHasTotal_of_bounded_support MF hnF a hbF
local instance originalAdditiveGroupLimit_additive :
    (lim (J := OrderDual ℕ) (C := AddCommGrpCat.{uA})).Additive := nativeLimitFunctor_additive

/-- **The original mapped additive-group kernel has zero ordinary first derived limit.**
For the same $F,M,a,p,n$, let $E_F$ be the actual window-to-leading-image kernel.
With the displayed native diagram model structures, the ordinary additive-group
limit satisfies $\operatorname{IsZero}(R^1\!\lim E_F)$. Its actual bonds
are invertible after $B=N_a^H(n)$. The native additive-group/module equivalence
is used only as an exact limit-preserving and epimorphism-reflecting reader.

Source: derived here. -/
lemma mappedOriginalAdditiveGroupKernel_derivedLimOne_isZero_of_strictSupport
    (p : ℕ) (n : ℤ) :
    IsZero (((lim (J := OrderDual ℕ) (C := AddCommGrpCat.{uA})).rightDerived 1).obj
      (productTotalWindowImageLiftKernelFunctor MF hnF p n)) := by
  let e := (forget₂ (ModuleCat.{uA} ℤ) AddCommGrpCat.{uA}).asEquivalence
  let G := e.inverse
  let E := productTotalWindowImageLiftKernelFunctor MF hnF p n
  let B := originalHorizontalLowerHomologyCutoff a n
  apply nativeSequentialDerivedLimOne_isZero_of_exactReader_eventually_isIso_bonds G E B
  intro t s ht hts
  have hc_t : originalHorizontalLowerHomologyCutoff a n ≤ p + t + 1 := by
    dsimp only [B] at ht
    omega
  have hc_s : originalHorizontalLowerHomologyCutoff a n ≤ p + s + 1 := by
    dsimp only [B] at ht
    omega
  letI : IsIso (E.map (homOfLE hts :
      (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ))) :=
    productTotalOriginalWindowImageLiftKernelBond_isIso_of_horizontalLowerSupport
      MF hnF a hbF p n (homOfLE hts) hc_s hc_t
  change IsIso (G.map (E.map (homOfLE hts)))
  infer_instance

/-- **The actual additive-group mapped window obstruction is zero.**
For the same original mapped windows, the native connecting map
$\delta_F:\lim I_F\to R^1\!\lim E_F$ is zero because its
original additive-group target is zero.

Source: derived here. -/
lemma mappedOriginalAdditiveGroupWindowObstruction_eq_zero_of_strictSupport
    (p : ℕ) (n : ℤ) : productTotalWindowDerivedLimitObstruction MF hnF p n = 0 :=
  (mappedOriginalAdditiveGroupKernel_derivedLimOne_isZero_of_strictSupport
    F M hneg a hbelow p n).eq_of_tgt _ _

/-- **The actual additive-group coherent-image lift map is epic.**
For the same mapped windows, the original canonical map
$\lim H^n(W_F)\to\lim I_F$ is epic. The exact connecting segment
and the proved zero obstruction give this epimorphism in additive groups.

Source: derived here. -/
lemma mappedOriginalAdditiveGroupCoherentImageLift_epi_of_strictSupport
    (p : ℕ) (n : ℤ) : Epi (productTotalWindowCoherentImageLift MF hnF p n) :=
  (productTotalWindowCoherentImageLift_epi_iff_derivedObstruction_eq_zero MF hnF p n).2
    (mappedOriginalAdditiveGroupWindowObstruction_eq_zero_of_strictSupport
      F M hneg a hbelow p n)

end HomologicalComplex₂
