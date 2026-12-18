/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionSequenceMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionQuotient

/-!
# The earned quotient square under actual sequence morphisms

The actual killed-class map sends the proved first-stage image into its
target counterpart. Native quotient mapping therefore produces the original
quotient map. The two earned obstruction equivalences intertwine it with the
actual image-component coefficient map on the boundary intersection.

No quotient-square outcome is a hypothesis; every square comes from the
original two short-complex morphisms and their shared image component.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelObstruction

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y A B I D Q A' B' I' D' Q' : C} (r : Retract X Y)
  (i : A ⟶ B) (p : B ⟶ I) (j : I ⟶ D) (q : D ⟶ Q)
  (i' : A' ⟶ B') (p' : B' ⟶ I') (j' : I' ⟶ D') (q' : D' ⟶ Q')
  (hip : i ≫ p = 0) (hjq : j ≫ q = 0)
  (hip' : i' ≫ p' = 0) (hjq' : j' ≫ q' = 0)

local notation "S₁" => ShortComplex.mk i p hip
local notation "S₂" => ShortComplex.mk j q hjq
local notation "S₁'" => ShortComplex.mk i' p' hip'
local notation "S₂'" => ShortComplex.mk j' q' hjq'

variable (a : S₁ ⟶ S₁') (b : S₂ ⟶ S₂') (hI : a.τ₃ = b.τ₁)
  (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
  (h₁' : S₁'.ShortExact) (h₂' : S₂'.ShortExact)

/-- **The actual killed-class map preserves the original first-stage representative.**
For the original sequence morphisms `a,b,hI`, actual first short exact
`h₁,h₁'` and degree `m`,
\(T(a_2)(\widehat C_i x)=\widehat C_{i'}(C_{a_1}x)\).

Source: the original first-sequence square and coefficient composition.
-/
theorem firstStageSequenceMap (m : ℕ) (x : sourceKernel r m A) :
    killedSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq' a b hI m
        (firstStageMap r i p j hip h₁ m x) =
      firstStageMap r i' p' j' hip' h₁' m (sourceKernelCoefficient r m a.τ₁ x) := by
  apply Subtype.ext
  change sourceKernelCoefficient r m a.τ₂ (sourceKernelCoefficient r m i x) =
    sourceKernelCoefficient r m i' (sourceKernelCoefficient r m a.τ₁ x)
  have hl := congrArg (fun f : sourceKernel r m A →+ sourceKernel r m B' => f x)
    (sourceKernelCoefficient_comp r m i a.τ₂)
  have hr := congrArg (fun f : sourceKernel r m A →+ sourceKernel r m B' => f x)
    (sourceKernelCoefficient_comp r m a.τ₁ i')
  calc
    _ = sourceKernelCoefficient r m (i ≫ a.τ₂) x := hl.symm
    _ = sourceKernelCoefficient r m (a.τ₁ ≫ i') x := by rw [a.comm₁₂]
    _ = _ := hr

/-- **The original actual killed-class map induces the native obstruction quotient map.**
For actual `r,a,b,hI,h₁,h₁'`, the map
\(T/N\to T'/N'\) is the native quotient map of the original `T(a₂)`.
Containment of the first-stage images is proved from the original first sequence.

Source: native quotient mapping and actual first-stage representative naturality.
-/
def quotientSequenceMap (m : ℕ) :
    killedClasses r p j m ⧸ firstStageImage r i p j hip h₁ m →+
      killedClasses r p' j' m ⧸ firstStageImage r i' p' j' hip' h₁' m :=
  QuotientAddGroup.map (firstStageImage r i p j hip h₁ m)
    (firstStageImage r i' p' j' hip' h₁' m)
    (killedSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq' a b hI m) (by
      intro k hk
      obtain ⟨x, rfl⟩ := hk
      exact ⟨sourceKernelCoefficient r m a.τ₁ x,
        (firstStageSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq'
          a b hI h₁ h₁' m x).symm⟩)

/-- **The actual quotient map retains the original killed-class representative.**
For actual `r,a,b,hI,h₁,h₁'` and `k ∈ T`,
\(Q(a,b)([k])=[T(a_2)k]\).

Source: the native quotient-map representative law.
-/
theorem quotientSequenceMap_mk (m : ℕ) (k : killedClasses r p j m) :
    quotientSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq' a b hI h₁ h₁' m
        (QuotientAddGroup.mk k) =
      QuotientAddGroup.mk
        (killedSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq' a b hI m k) := by
  exact QuotientAddGroup.map_mk _ _ _ _ _

/-- **The earned obstruction equivalences satisfy the actual original quotient naturality square.**
For actual `r,a,b,hI,h₁,h₂,h₁',h₂'`, `n+1=m` and `z ∈ T/N`,
\(\bar\omega' Q(a,b)(z)=J(a_3)\bar\omega(z)\).
The square is a conclusion of the original coefficient/sequence maps.

Source: the earned quotient representative formulas and original image-component square.
-/
theorem quotientSequenceMap_naturality {n m : ℕ} (h : n + 1 = m)
    (z : killedClasses r p j m ⧸ firstStageImage r i p j hip h₁ m) :
    quotientComparison r i' p' j' q' hip' hjq' h₁' h₂' h
        (quotientSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq'
          a b hI h₁ h₁' m z) =
      obstructionSequenceMap r i p j q i' p' j' q' hip hjq hip' hjq'
        a b hI h₂ h₂' h (quotientComparison r i p j q hip hjq h₁ h₂ h z) := by
  refine Quotient.inductionOn' z ?_
  intro k
  rw [quotientSequenceMap_mk, quotientComparison_mk, quotientComparison_mk]
  apply Subtype.ext
  change sourceKernelCoefficient r m p' (sourceKernelCoefficient r m a.τ₂ k.val) =
    sourceKernelCoefficient r m a.τ₃ (sourceKernelCoefficient r m p k.val)
  have hl := congrArg (fun f : sourceKernel r m B →+ sourceKernel r m I' => f k.val)
    (sourceKernelCoefficient_comp r m a.τ₂ p')
  have hr := congrArg (fun f : sourceKernel r m B →+ sourceKernel r m I' => f k.val)
    (sourceKernelCoefficient_comp r m p a.τ₃)
  calc
    _ = sourceKernelCoefficient r m (a.τ₂ ≫ p') k.val := hl.symm
    _ = sourceKernelCoefficient r m (p ≫ a.τ₃) k.val := by rw [a.comm₂₃]
    _ = _ := hr

end CategoryTheory.Abelian.Ext.SourceKernelObstruction
