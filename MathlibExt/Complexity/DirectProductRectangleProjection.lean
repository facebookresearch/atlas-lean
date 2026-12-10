/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **A dense monochromatic projection of a product cover.** Suppose $L$ rectangles cover
$k$ copies of a communication problem, with each coordinate's output fixed throughout each
rectangle. For any test set of input pairs, some monochromatic rectangle of the original
problem captures $m$ of its pairs, where $L m^k$ is at least the $k$th power of the test-set
size. This includes a protocol cover with $L\leq 2^c$ for communication cost $c$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Claim 1.31, pp. 28–29.
The statement uses the rectangle-cover hypothesis in the proof. -/
theorem large_monochromatic_projection {X Y I : Type*} [Fintype I] [Nonempty I] [DecidableEq X]
    [DecidableEq Y] {k : ℕ} (hk : 0 < k) (S : Finset (X × Y)) (f : X → Y → Bool)
    (A : I → Finset (Fin k → X)) (B : I → Finset (Fin k → Y)) (out : I → Fin k → Bool)
    (cover : ∀ z : Fin k → S, ∃ r, (fun i => (z i).val.1) ∈ A r ∧ (fun i => (z i).val.2) ∈ B r)
    (mono : ∀ r, ∀ x ∈ A r, ∀ y ∈ B r, ∀ i, f (x i) (y i) = out r i) :
    ∃ (U : Finset X) (V : Finset Y) (b : Bool), (∀ x ∈ U, ∀ y ∈ V, f x y = b) ∧
      S.card ^ k ≤ Fintype.card I * (S.filter (fun z => z.1 ∈ U ∧ z.2 ∈ V)).card ^ k := by
  classical
  let U (r : I) (i : Fin k) := (A r).image (fun x => x i)
  let V (r : I) (i : Fin k) := (B r).image (fun y => y i)
  let good (r : I) (i : Fin k) := S.filter (fun z => z.1 ∈ U r i ∧ z.2 ∈ V r i)
  let K (r : I) := univ.filter fun z : Fin k → S =>
    (fun i => (z i).val.1) ∈ A r ∧ (fun i => (z i).val.2) ∈ B r
  have hit : univ ⊆ univ.biUnion K := by
    intro z _; obtain ⟨r,h⟩ := cover z
    exact mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨⟨r,i⟩,_,best⟩ := (univ : Finset (I × Fin k)).exists_max_image
    (fun p => (good p.1 p.2).card) univ_nonempty
  refine ⟨U r i,V r i,out r i, ?_, ?_⟩
  · intro x hx y hy; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mono r _ ha _ hb i
  · have count (j : I) : (K j).card ≤ (good r i).card ^ k := by
      let encode (z : K j) (a : Fin k) : good j a := ⟨(z.val a).val,mem_filter.mpr
        ⟨(z.val a).2,mem_image_of_mem _ (mem_filter.mp z.2).2.1,
          mem_image_of_mem _ (mem_filter.mp z.2).2.2⟩⟩
      have inj : Function.Injective encode := fun z w h => Subtype.ext (funext fun a =>
        Subtype.ext (congrArg (fun v : good j a => v.val) (congrFun h a)))
      have le := Fintype.card_le_of_injective encode inj
      simp only [Fintype.card_coe,Fintype.card_pi] at le
      exact le.trans ((prod_le_prod (fun a _ => best (j,a) (mem_univ _))).trans_eq (by simp))
    have le := (card_le_card hit).trans (card_biUnion_le.trans (sum_le_sum fun j _ => count j))
    simpa [Fintype.card_fun] using le

end MathlibExt.Computability.CommunicationComplexity
