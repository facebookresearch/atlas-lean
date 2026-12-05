/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.FamilyMap
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Additive and scalar family maps

Actual factors into target subobjects show that sums and scalar multiples preserve
families. Their induced intersection, sum and quotient maps retain the same linear
operations by their ambient-arrow and cokernel-projection equations.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v w t r

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasImages C] [HasPullbacks C]
variable {X Y : C}

lemma addition_preserves (f g : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (hf : («exists» f).obj U ≤ V) (hg : («exists» g).obj U ≤ V) :
    («exists» (f + g)).obj U ≤ V :=
  exists_le_of_comm (f + g) (between f U V hf + between g U V hg) (by
    rw [Preadditive.add_comp, between_arrow, between_arrow, Preadditive.comp_add])

lemma between_add (f g : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (hf : («exists» f).obj U ≤ V) (hg : («exists» g).obj U ≤ V) :
    between (f + g) U V (addition_preserves f g U V hf hg) =
      between f U V hf + between g U V hg := by
  apply (cancel_mono V.arrow).1
  rw [between_arrow, Preadditive.add_comp, between_arrow, between_arrow, Preadditive.comp_add]

lemma zero_preserves (U : Subobject X) (V : Subobject Y) : («exists» (0 : X ⟶ Y)).obj U ≤ V :=
  exists_le_of_comm 0 (0 : (U : C) ⟶ (V : C)) (by simp)

lemma between_zero (U : Subobject X) (V : Subobject Y) :
    between (0 : X ⟶ Y) U V (zero_preserves U V) = 0 := by
  apply (cancel_mono V.arrow).1
  rw [between_arrow, comp_zero, zero_comp]

variable {ι : Sort w} {κ : Sort t}

section Inf
variable [∀ A : C, CompleteSemilatticeInf (Subobject A)]

lemma infMap_add (f g : X ⟶ Y) (U : ι → Subobject X) (V : ι → Subobject Y)
    (hf : ∀ i, («exists» f).obj (U i) ≤ V i) (hg : ∀ i, («exists» g).obj (U i) ≤ V i) :
    infMap (f + g) U V (fun i => addition_preserves f g (U i) (V i) (hf i) (hg i)) =
      infMap f U V hf + infMap g U V hg := by
  apply (cancel_mono (⨅ i, V i).arrow).1
  rw [infMap_arrow, Preadditive.add_comp, infMap_arrow, infMap_arrow, Preadditive.comp_add]

end Inf

section Sup
variable [∀ A : C, CompleteSemilatticeSup (Subobject A)]

lemma supMap_add (f g : X ⟶ Y) (U : κ → Subobject X) (V : κ → Subobject Y)
    (hf : ∀ j, («exists» f).obj (U j) ≤ V j) (hg : ∀ j, («exists» g).obj (U j) ≤ V j) :
    supMap (f + g) U V (fun j => addition_preserves f g (U j) (V j) (hf j) (hg j)) =
      supMap f U V hf + supMap g U V hg := by
  apply (cancel_mono (⨆ j, V j).arrow).1
  rw [supMap_arrow, Preadditive.add_comp, supMap_arrow, supMap_arrow, Preadditive.comp_add]

end Sup

section Scalar
variable (R : Type r) [Semiring R] [Linear R C]

lemma scalar_preserves (a : R) (f : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (hf : («exists» f).obj U ≤ V) : («exists» (a • f)).obj U ≤ V :=
  exists_le_of_comm (a • f) (a • between f U V hf) (by
    rw [Linear.smul_comp, between_arrow, Linear.comp_smul])

lemma between_smul (a : R) (f : X ⟶ Y) (U : Subobject X) (V : Subobject Y)
    (hf : («exists» f).obj U ≤ V) :
    between (a • f) U V (scalar_preserves R a f U V hf) = a • between f U V hf := by
  apply (cancel_mono V.arrow).1
  rw [between_arrow, Linear.smul_comp, between_arrow, Linear.comp_smul]

lemma infMap_smul [∀ A : C, CompleteSemilatticeInf (Subobject A)]
    (a : R) (f : X ⟶ Y) (U : ι → Subobject X) (V : ι → Subobject Y)
    (hf : ∀ i, («exists» f).obj (U i) ≤ V i) :
    infMap (a • f) U V (fun i => scalar_preserves R a f (U i) (V i) (hf i)) =
      a • infMap f U V hf := by
  apply (cancel_mono (⨅ i, V i).arrow).1
  rw [infMap_arrow, Linear.smul_comp, infMap_arrow, Linear.comp_smul]

lemma supMap_smul [∀ A : C, CompleteSemilatticeSup (Subobject A)]
    (a : R) (f : X ⟶ Y) (U : κ → Subobject X) (V : κ → Subobject Y)
    (hf : ∀ j, («exists» f).obj (U j) ≤ V j) :
    supMap (a • f) U V (fun j => scalar_preserves R a f (U j) (V j) (hf j)) =
      a • supMap f U V hf := by
  apply (cancel_mono (⨆ j, V j).arrow).1
  rw [supMap_arrow, Linear.smul_comp, supMap_arrow, Linear.comp_smul]

end Scalar

section Quotient
variable [∀ A : C, CompleteSemilatticeInf (Subobject A)]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)] [HasCokernels C]

lemma familyCokernelMap_add (f g : X ⟶ Y)
    (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hfB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j) (hfZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i)
    (hgB : ∀ j, («exists» g).obj (Bs j) ≤ Bt j) (hgZ : ∀ i, («exists» g).obj (Zs i) ≤ Zt i) :
    familyCokernelMap (f + g) Bs Zs Bt Zt hs ht
      (fun j => addition_preserves f g (Bs j) (Bt j) (hfB j) (hgB j))
      (fun i => addition_preserves f g (Zs i) (Zt i) (hfZ i) (hgZ i)) =
    familyCokernelMap f Bs Zs Bt Zt hs ht hfB hfZ +
      familyCokernelMap g Bs Zs Bt Zt hs ht hgB hgZ := by
  apply (cancel_epi (cokernel.π (ofLE _ _ (sum_le_intersection Bs Zs hs)))).1
  rw [familyCokernelMap_π, infMap_add, Preadditive.add_comp, Preadditive.comp_add,
    familyCokernelMap_π, familyCokernelMap_π]

lemma familyCokernelMap_smul (R : Type r) [Semiring R] [Linear R C]
    (a : R) (f : X ⟶ Y) (Bs : κ → Subobject X) (Zs : ι → Subobject X)
    (Bt : κ → Subobject Y) (Zt : ι → Subobject Y)
    (hs : ∀ j i, Bs j ≤ Zs i) (ht : ∀ j i, Bt j ≤ Zt i)
    (hfB : ∀ j, («exists» f).obj (Bs j) ≤ Bt j) (hfZ : ∀ i, («exists» f).obj (Zs i) ≤ Zt i) :
    familyCokernelMap (a • f) Bs Zs Bt Zt hs ht
      (fun j => scalar_preserves R a f (Bs j) (Bt j) (hfB j))
      (fun i => scalar_preserves R a f (Zs i) (Zt i) (hfZ i)) =
      a • familyCokernelMap f Bs Zs Bt Zt hs ht hfB hfZ := by
  apply (cancel_epi (cokernel.π (ofLE _ _ (sum_le_intersection Bs Zs hs)))).1
  rw [familyCokernelMap_π, infMap_smul, Linear.smul_comp,
    Linear.comp_smul, familyCokernelMap_π]

end Quotient
end CategoryTheory.Subobject
