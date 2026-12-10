/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **Triangle detection encodes three-set intersection.** A label $(a,q)$ specifies one edge
on each of three pairs of vertex classes, joining the positions $a,a+q,a+2q$. Take three
finite sets of labels whose steps all lie in a set $Q$ containing no nonconstant three-term
arithmetic progression. Keep the first edge type from the first set, the second type from the
second set, and the third type from the third. A triangle survives exactly when a label belongs
to all three sets. The vertex classes are distinct even if their integer coordinates coincide.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 9, Claim 9.3 and the construction following it, pp.
108–109, Figures 9.2–9.3.
This is the edge-filtering part of the reduction; no quantitative count of triangles
or round lower bound is asserted. -/
theorem triangle_iff_common_label (Q : Set ℤ)
    (free : ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ Q, u + w = 2 * v → u = w)
    (X Y Z : Finset (ℤ × ℤ)) (valid : ∀ p ∈ X ∪ Y ∪ Z, p.2 ∈ Q) :
    (∃ a b c : ℤ, (a,b) ∈ X.image (fun p => (p.1,p.1+p.2)) ∧
      (b,c) ∈ Y.image (fun p => (p.1+p.2,p.1+2*p.2)) ∧
      (a,c) ∈ Z.image (fun p => (p.1,p.1+2*p.2))) ↔ (X ∩ Y ∩ Z).Nonempty := by
  constructor
  · rintro ⟨a,b,c,hx,hy,hz⟩
    obtain ⟨⟨x,u⟩,hu,e₁⟩ := mem_image.mp hx
    obtain ⟨⟨y,w⟩,hw,e₂⟩ := mem_image.mp hy
    obtain ⟨⟨z,v⟩,hv,e₃⟩ := mem_image.mp hz
    simp only [Prod.mk.injEq] at e₁ e₂ e₃
    have U := valid _ (mem_union_left _ (mem_union_left _ hu))
    have W := valid _ (mem_union_left _ (mem_union_right _ hw))
    have V := valid _ (mem_union_right _ hv)
    have step := free u U v V w W (by omega)
    have e : v = u := by omega
    have a₁ : x = y := by omega
    have a₂ : x = z := by omega
    subst w; subst v; subst y; subst z
    exact ⟨_, mem_inter.mpr ⟨mem_inter.mpr ⟨hu,hw⟩,hv⟩⟩
  · rintro ⟨⟨a,q⟩,h⟩
    have ⟨hxy,hz⟩ := mem_inter.mp h
    have ⟨hx,hy⟩ := mem_inter.mp hxy
    exact ⟨a,a+q,a+2*q,mem_image_of_mem _ hx,mem_image_of_mem _ hy,mem_image_of_mem _ hz⟩

end MathlibExt.Computability.CommunicationComplexity
