/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Actual native connecting-map normalization at a zero endomorphism

For an abelian category D, object A and actual k:A⟶A with k=0,
the kernel inclusion and cokernel projection of k are isomorphisms by
the native zero-arrow results. Under these earned charts, the native
connecting map of kernelCokernelCompSequence(k,k) is -1_A.

The charts are constructed from the actual zero equality; no expected
connecting-map identity or supplied object-model isomorphism is assumed.
The sign is the original native negative kernel-inclusion/cokernel-projection factor.

Source: native δ_fac, kernel.ι_of_zero and cokernel.π_of_zero.
-/

public section

universe uD vD

namespace CategoryTheory

open CategoryTheory.Limits

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The actual native connecting map of a zero endomorphism pair normalizes
to negative identity.**

For A:D,k:A⟶A and actual hk:k=0, let e=asIso(kernel.ι k) and
u=asIso(cokernel.π k), earned from hk. Then
\[
 e.\mathrm{inv}\,\delta(k,k)\,u.\mathrm{inv}=-1_A.
\]
The statement keeps the native negative sign and actual canonical charts.

Source: native δ_fac and isomorphism inverse laws. -/
lemma nativeZeroEndomorphismConnecting_normalized
    (A : D) (k : A ⟶ A) (hk : k = 0) :
    letI : IsIso (kernel.ι k) := kernel.ι_of_zero hk
    letI : IsIso (cokernel.π k) := cokernel.π_of_zero hk
    (asIso (kernel.ι k)).inv ≫ kernelCokernelCompSequence.δ k k ≫
      (asIso (cokernel.π k)).inv = -(𝟙 A) := by
  letI : IsIso (kernel.ι k) := kernel.ι_of_zero hk
  letI : IsIso (cokernel.π k) := cokernel.π_of_zero hk
  let e := asIso (kernel.ι k)
  let u := asIso (cokernel.π k)
  change e.inv ≫ kernelCokernelCompSequence.δ k k ≫ u.inv = -(𝟙 A)
  have hd : kernelCokernelCompSequence.δ k k = -e.hom ≫ u.hom :=
    kernelCokernelCompSequence.δ_fac k k
  rw [hd]
  simp only [Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

end CategoryTheory
