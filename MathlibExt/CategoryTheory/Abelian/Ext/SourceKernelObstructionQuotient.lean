/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionMap

/-!
# The earned canonical quotient of actual killed source-kernel classes

The specific original obstruction map is onto the actual image/boundary
intersection. Its kernel is the proved first-stage image. Native quotient
transport and `QuotientAddGroup.quotientKerEquivOfSurjective` therefore give
the canonical additive equivalence. Its original representative formula
detects precisely which killed classes have the same obstruction.

No quotient equivalence, surjectivity or kernel equality is an input premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelObstruction

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y A B I D Q : C} (r : Retract X Y)
  (i : A ⟶ B) (p : B ⟶ I) (j : I ⟶ D) (q : D ⟶ Q)
  (hip : i ≫ p = 0) (hjq : j ≫ q = 0)

local notation "S₁" => ShortComplex.mk i p hip
local notation "S₂" => ShortComplex.mk j q hjq

/-- **The actual first-stage subgroup is the range inside the killed classes.**
For original `r,i,p,j`, actual `h₁ : S₁.ShortExact` and degree `m`,
\(N=\operatorname{range}\widehat C_i\subseteq T\).

Source: the original proved first-stage corestriction.
-/
abbrev firstStageImage (h₁ : S₁.ShortExact) (m : ℕ) :
    AddSubgroup (killedClasses r p j m) := (firstStageMap r i p j hip h₁ m).range

/-- **The actual obstruction quotient is canonically the image/boundary intersection.**
For original `r,i,p,j,q`, actual short exact `h₁,h₂` and `n+1=m`,
\(T/\operatorname{range}\widehat C_i\simeq_+J\), where
\(T=\ker C_{j\circ p}\) and \(J=\operatorname{range}C_p\cap\operatorname{range}d_2\).
The map is induced by the actual `ω(k)=C_p(k)` on restricted source-kernel groups.

Source: the proved obstruction-map kernel/surjectivity and native first isomorphism theorem.
-/
def quotientComparison (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    {n m : ℕ} (h : n + 1 = m) :
    killedClasses r p j m ⧸ firstStageImage r i p j hip h₁ m ≃+
      obstructionClasses r p j q hjq h₂ h :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (obstructionMap_kernel r i p j q hip hjq h₁ h₂ h).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (obstructionMap r p j q hjq h₂ h)
      (obstructionMap_surjective r p j q hjq h₂ h))

/-- **The earned quotient equivalence has the original obstruction-map representative value.**
For the original actual `r,h₁,h₂,h` and `k ∈ T`,
\(\overline\omega([k])=\omega(k)\).

Source: the native quotient representative formulas.
-/
theorem quotientComparison_mk (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    {n m : ℕ} (h : n + 1 = m) (k : killedClasses r p j m) :
    quotientComparison r i p j q hip hjq h₁ h₂ h (QuotientAddGroup.mk k) =
      obstructionMap r p j q hjq h₂ h k := by
  change (QuotientAddGroup.quotientKerEquivOfSurjective
    (obstructionMap r p j q hjq h₂ h)
    (obstructionMap_surjective r p j q hjq h₂ h))
    (QuotientAddGroup.quotientAddEquivOfEq
      (obstructionMap_kernel r i p j q hip hjq h₁ h₂ h).symm
      (QuotientAddGroup.mk k)) = obstructionMap r p j q hjq h₂ h k
  rw [QuotientAddGroup.quotientAddEquivOfEq_mk]
  change QuotientAddGroup.kerLift (obstructionMap r p j q hjq h₂ h)
    (QuotientAddGroup.mk k) = obstructionMap r p j q hjq h₂ h k
  exact QuotientAddGroup.kerLift_mk _ _

/-- **The original quotient class vanishes exactly when its actual image-stage class vanishes.**
For actual `r,h₁,h₂,h` and `k ∈ T`,
\([k]=0\iff C_p(k)=0\). The first-stage image is the proved kernel of `ω`.

Source: the earned quotient representative formula and actual kernel identification.
-/
theorem quotient_class_zero_iff (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    {n m : ℕ} (h : n + 1 = m) (k : killedClasses r p j m) :
    (QuotientAddGroup.mk k : killedClasses r p j m ⧸ firstStageImage r i p j hip h₁ m) = 0 ↔
      sourceKernelCoefficient r m p k.val = 0 := by
  have he : (firstStageMap r i p j hip h₁ m).range =
      (obstructionMap r p j q hjq h₂ h).ker :=
    (obstructionMap_kernel r i p j q hip hjq h₁ h₂ h).symm
  rw [QuotientAddGroup.eq_zero_iff, he]
  change obstructionMap r p j q hjq h₂ h k = 0 ↔ sourceKernelCoefficient r m p k.val = 0
  constructor
  · exact fun hk => congrArg (fun a : obstructionClasses r p j q hjq h₂ h => a.val) hk
  · intro hk
    apply Subtype.ext
    exact hk

/-- **The original obstruction quotient identifies exactly equal image-stage classes.**
For actual `r,h₁,h₂,h` and `k,ℓ ∈ T`,
\([k]=[\ell]\iff C_p(k)=C_p(\ell)\).
This uses the earned canonical equivalence, not an expected comparison.

Source: the actual representative formula and canonical quotient injectivity.
-/
theorem quotient_class_eq_iff (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    {n m : ℕ} (h : n + 1 = m) (k ℓ : killedClasses r p j m) :
    (QuotientAddGroup.mk k : killedClasses r p j m ⧸ firstStageImage r i p j hip h₁ m) =
        QuotientAddGroup.mk ℓ ↔
      sourceKernelCoefficient r m p k.val = sourceKernelCoefficient r m p ℓ.val := by
  constructor
  · intro hkℓ
    have he := congrArg (quotientComparison r i p j q hip hjq h₁ h₂ h) hkℓ
    rw [quotientComparison_mk, quotientComparison_mk] at he
    exact congrArg (fun a : obstructionClasses r p j q hjq h₂ h => a.val) he
  · intro hkℓ
    apply (quotientComparison r i p j q hip hjq h₁ h₂ h).injective
    rw [quotientComparison_mk, quotientComparison_mk]
    apply Subtype.ext
    exact hkℓ

end CategoryTheory.Abelian.Ext.SourceKernelObstruction
