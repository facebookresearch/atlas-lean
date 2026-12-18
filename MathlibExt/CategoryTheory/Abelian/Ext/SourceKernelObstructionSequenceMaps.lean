/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelObstructionMap
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelBoundaryNaturality

/-!
# Actual sequence morphisms on the kernel obstruction map

Two original short exact sequence morphisms with the same image component
carry killed coefficient classes to killed classes and carry the actual
image/boundary intersection to its counterpart. Their underlying maps are
the original source-kernel coefficient maps. The boundary-range proof uses
the actual native extension-class naturality square, not a desired quotient
comparison premise.

This is a new typed source boundary; the reviewed sixteen-source packet is
unchanged and its actual publication receipt remains a separate gate.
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

/-- **The two actual sequence morphisms give the original composite coefficient square.**
For `a,b` with the same image component `hI`,
\(j' p' a_2=b_2jp\) in ordinary composition order.

Source: the original two short-complex squares and category associativity.
-/
include hI in
private theorem composite_square : a.τ₂ ≫ (p' ≫ j') = (p ≫ j) ≫ b.τ₂ := by
  calc
    _ = (a.τ₂ ≫ p') ≫ j' := (Category.assoc _ _ _).symm
    _ = (p ≫ a.τ₃) ≫ j' := by rw [a.comm₂₃]
    _ = p ≫ (b.τ₁ ≫ j') := by rw [Category.assoc, hI]
    _ = p ≫ (j ≫ b.τ₂) := by rw [b.comm₁₂]
    _ = _ := (Category.assoc _ _ _).symm

/-- **The actual middle coefficient map preserves killed source-kernel classes.**
For original `r,a,b,hI` and degree `m`,
\(T\to T',\ k\mapsto C_{a_2}(k)\), where
\(T=\ker C_{j\circ p}\) and \(T'=\ker C_{j'\circ p'}\).
Membership is proved from the actual composite square.

Source: existing coefficient composition and the original sequence morphisms.
-/
def killedSequenceMap (m : ℕ) :
    killedClasses r p j m →+ killedClasses r p' j' m where
  toFun k := ⟨sourceKernelCoefficient r m a.τ₂ k.val, by
    have hk : sourceKernelCoefficient r m (p ≫ j) k.val = 0 := k.property
    have hleft := congrArg
      (fun f : sourceKernel r m B →+ sourceKernel r m D' => f k.val)
      (sourceKernelCoefficient_comp r m a.τ₂ (p' ≫ j'))
    have hright := congrArg
      (fun f : sourceKernel r m B →+ sourceKernel r m D' => f k.val)
      (sourceKernelCoefficient_comp r m (p ≫ j) b.τ₂)
    change sourceKernelCoefficient r m (p' ≫ j')
      (sourceKernelCoefficient r m a.τ₂ k.val) = 0
    calc
      _ = sourceKernelCoefficient r m (a.τ₂ ≫ (p' ≫ j')) k.val := hleft.symm
      _ = sourceKernelCoefficient r m ((p ≫ j) ≫ b.τ₂) k.val := by
        rw [composite_square]
      _ = sourceKernelCoefficient r m b.τ₂ (sourceKernelCoefficient r m (p ≫ j) k.val) :=
        hright
      _ = 0 := by rw [hk, (sourceKernelCoefficient r m b.τ₂).map_zero]⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelCoefficient r m a.τ₂).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelCoefficient r m a.τ₂).map_add k.val ℓ.val

/-- **The shared actual image component preserves both obstruction-range memberships.**
For original `r,a,b,hI`, actual second-sequence short exact proofs `h₂,h₂'`
and `n+1=m`, \(J\to J',\ z\mapsto C_{a_3}(z)\).
Image membership uses `a`; boundary membership uses the native square for `b`.

Source: original coefficient composition and actual kernel-boundary naturality.
-/
def obstructionSequenceMap (h₂ : S₂.ShortExact) (h₂' : S₂'.ShortExact)
    {n m : ℕ} (h : n + 1 = m) :
    obstructionClasses r p j q hjq h₂ h →+
      obstructionClasses r p' j' q' hjq' h₂' h where
  toFun z := ⟨sourceKernelCoefficient r m a.τ₃ z.val, by
    obtain ⟨k, hk⟩ := z.property.1
    obtain ⟨c, hc⟩ := z.property.2
    constructor
    · refine ⟨sourceKernelCoefficient r m a.τ₂ k, ?_⟩
      have hleft := congrArg
        (fun f : sourceKernel r m B →+ sourceKernel r m I' => f k)
        (sourceKernelCoefficient_comp r m a.τ₂ p')
      have hright := congrArg
        (fun f : sourceKernel r m B →+ sourceKernel r m I' => f k)
        (sourceKernelCoefficient_comp r m p a.τ₃)
      calc
        _ = sourceKernelCoefficient r m (a.τ₂ ≫ p') k := hleft.symm
        _ = sourceKernelCoefficient r m (p ≫ a.τ₃) k := by rw [a.comm₂₃]
        _ = sourceKernelCoefficient r m a.τ₃ (sourceKernelCoefficient r m p k) := hright
        _ = _ := congrArg (sourceKernelCoefficient r m a.τ₃) hk
    · refine ⟨sourceKernelCoefficient r n b.τ₃ c, ?_⟩
      calc
        _ = sourceKernelCoefficient r m b.τ₁ (sourceKernelRightComp r n h₂.extClass h c) :=
          (SourceKernelExact.boundary_naturality r h₂ h₂' b h c).symm
        _ = sourceKernelCoefficient r m b.τ₁ z.val :=
          congrArg (sourceKernelCoefficient r m b.τ₁) hc
        _ = _ := by rw [hI]⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelCoefficient r m a.τ₃).map_zero
  map_add' k ℓ := by
    apply Subtype.ext
    exact (sourceKernelCoefficient r m a.τ₃).map_add k.val ℓ.val

end CategoryTheory.Abelian.Ext.SourceKernelObstruction
