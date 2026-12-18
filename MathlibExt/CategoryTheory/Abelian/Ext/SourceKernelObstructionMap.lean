/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelImageObstruction
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The actual restricted source-kernel obstruction map

For two actual short exact sequences `A → B → I` and `I → D → Q`, the
coefficient `p ≫ j` acts on the already-defined source-kernel Ext groups.
The original `C_p` corestricts its killed classes to the intersection of
its range and the actual second-sequence boundary range. Surjectivity and
its kernel use the reviewed source-kernel lifting/exactness statements.

All `C` maps below are restricted source-kernel maps, not full Ext maps.
There is no inheritance of exactness merely by restricting a native map.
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

/-- **The original killed classes form the kernel of the restricted coefficient map.**
For `r : Retract X Y`, original `p : B ⟶ I`, `j : I ⟶ D`, and degree `m`,
\(T=\ker(C_{j\circ p}:K_r^m(B)\to K_r^m(D))\).

Source: the native additive kernel of the existing source-kernel coefficient map.
-/
abbrev killedClasses (m : ℕ) : AddSubgroup (sourceKernel r m B) :=
  (sourceKernelCoefficient r m (p ≫ j)).ker

/-- **The actual obstruction group intersects the image-stage and boundary ranges.**
For `r,p,j,q`, actual `h₂ : S₂.ShortExact` and `n+1=m`,
\(J=\operatorname{range}C_p\cap\operatorname{range}(-\cdot[S_2])\subseteq K_r^m(I)\).

Source: native additive ranges of the two existing restricted kernel maps.
-/
abbrev obstructionClasses (h₂ : S₂.ShortExact) {n m : ℕ} (h : n + 1 = m) :
    AddSubgroup (sourceKernel r m I) :=
  (sourceKernelCoefficient r m p).range ⊓ (sourceKernelRightComp r n h₂.extClass h).range

/-- **The actual image-stage map corestricts killed classes into the obstruction intersection.**
For the original `r,p,j,q`, actual `h₂` and `n+1=m`,
\(\omega:T\to J,\ \omega(k)=C_p(k)\).
Boundary membership uses the proved source-kernel obstruction lift.

Source: the reviewed source-kernel factorization obstruction theorem.
-/
def obstructionMap (h₂ : S₂.ShortExact) {n m : ℕ} (h : n + 1 = m) :
    killedClasses r p j m →+ obstructionClasses r p j q hjq h₂ h where
  toFun k := ⟨sourceKernelCoefficient r m p k.val, by
    have hk : sourceKernelCoefficient r m (p ≫ j) k.val = 0 := k.property
    have hb := (SourceKernelExact.coefficient_factorization_obstruction
      (r := r) (p := p) (j := j) (q := q) (hjq := hjq) (h₂ := h₂)
      h (p ≫ j) rfl k.val).1 hk
    exact ⟨⟨k.val, rfl⟩, hb⟩⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelCoefficient r m p).map_zero
  map_add' a b := by
    apply Subtype.ext
    exact (sourceKernelCoefficient r m p).map_add a.val b.val

/-- **The actual obstruction map has the original `C_p` value.**
For `r,p,j,q,h₂,h` and `k ∈ T`, \(\operatorname{val}(\omega k)=C_p(k)\).

Source: the displayed original corestriction.
-/
theorem obstructionMap_val (h₂ : S₂.ShortExact) {n m : ℕ} (h : n + 1 = m)
    (k : killedClasses r p j m) :
    (obstructionMap r p j q hjq h₂ h k).val = sourceKernelCoefficient r m p k.val := rfl

/-- **Every actual image/boundary intersection class lifts to a killed original class.**
For the original `r,p,j,q,h₂,h`, \(\omega:T\to J\) is surjective.
The image-range witness supplies `k`; its boundary-range witness proves `C_{j∘p}k=0`.

Source: the reviewed restricted source-kernel obstruction criterion.
-/
theorem obstructionMap_surjective (h₂ : S₂.ShortExact) {n m : ℕ} (h : n + 1 = m) :
    Function.Surjective (obstructionMap r p j q hjq h₂ h) := by
  intro z
  obtain ⟨k, hk⟩ := z.property.1
  obtain ⟨a, ha⟩ := z.property.2
  have ht : sourceKernelCoefficient r m (p ≫ j) k = 0 :=
    (SourceKernelExact.coefficient_factorization_obstruction
      (r := r) (p := p) (j := j) (q := q) (hjq := hjq) (h₂ := h₂)
      h (p ≫ j) rfl k).2 ⟨a, ha.trans hk.symm⟩
  refine ⟨⟨k, ht⟩, ?_⟩
  apply Subtype.ext
  exact hk

/-- **The original first-stage map corestricts into the killed coefficient classes.**
For `r,i,p,j`, actual `h₁ : S₁.ShortExact` and degree `m`,
\(\widehat C_i:K_r^m(A)\to T,\ \widehat C_i(a)=C_i(a)\).
Its membership is earned from the proved restricted coefficient exactness.

Source: the reviewed kernel coefficient-image exactness.
-/
def firstStageMap (h₁ : S₁.ShortExact) (m : ℕ) :
    sourceKernel r m A →+ killedClasses r p j m where
  toFun a := ⟨sourceKernelCoefficient r m i a, by
    have hp : sourceKernelCoefficient r m p (sourceKernelCoefficient r m i a) = 0 :=
      (SourceKernelExact.coefficient_lift_iff r h₁ (sourceKernelCoefficient r m i a)).2
        ⟨a, rfl⟩
    have hf := congrArg
      (fun f : sourceKernel r m B →+ sourceKernel r m D => f (sourceKernelCoefficient r m i a))
      (sourceKernelCoefficient_comp r m p j)
    change sourceKernelCoefficient r m (p ≫ j) (sourceKernelCoefficient r m i a) = 0
    calc
      _ = sourceKernelCoefficient r m j
          (sourceKernelCoefficient r m p (sourceKernelCoefficient r m i a)) := hf
      _ = 0 := by rw [hp, (sourceKernelCoefficient r m j).map_zero]⟩
  map_zero' := by apply Subtype.ext; exact (sourceKernelCoefficient r m i).map_zero
  map_add' a b := by
    apply Subtype.ext
    exact (sourceKernelCoefficient r m i).map_add a b

/-- **The obstruction-map kernel is exactly the actual first-stage image.**
For both actual short exact sequences `h₁,h₂`, original `r` and `n+1=m`,
\(\ker\omega=\operatorname{range}\widehat C_i\) as subgroups of `T`.
The forward lift uses the proved restricted source-kernel exactness.

Source: the reviewed first-sequence coefficient-image lift.
-/
theorem obstructionMap_kernel (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    {n m : ℕ} (h : n + 1 = m) :
    (obstructionMap r p j q hjq h₂ h).ker = (firstStageMap r i p j hip h₁ m).range := by
  apply AddSubgroup.ext
  intro k
  change obstructionMap r p j q hjq h₂ h k = 0 ↔
    ∃ a : sourceKernel r m A, firstStageMap r i p j hip h₁ m a = k
  constructor
  · intro hk
    have hp : sourceKernelCoefficient r m p k.val = 0 :=
      congrArg (fun a : obstructionClasses r p j q hjq h₂ h => a.val) hk
    obtain ⟨a, ha⟩ := SourceKernelExact.coefficient_lift r h₁ k.val hp
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    exact (SourceKernelExact.coefficient_lift_iff r h₁ (sourceKernelCoefficient r m i a)).2
      ⟨a, rfl⟩

end CategoryTheory.Abelian.Ext.SourceKernelObstruction
