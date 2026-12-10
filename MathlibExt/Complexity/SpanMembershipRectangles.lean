/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Module Submodule

/-- **Sizes of one-rectangles for span membership.** Consider vectors of length $n$ over the
binary field and subspaces of dimension $h$. Suppose each vector from a row set $A$ belongs
to every subspace in a column set $B$. If $r$ is the dimension spanned by $A$, then
$|A|\le 2^r$ and $|B|\le (2^n)^{\max\{h-r,0\}}$. Each pair in $A\times B$ is thus a
positive instance of the problem of testing whether a given vector lies in a given subspace.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Claim 1.21, pp. 24–25.
The source takes $h=n/2$ and states the bound using the logarithm of the row count. -/
theorem span_membership_rectangle {n h : ℕ} (A : Finset (Fin n → ZMod 2))
    (B : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (dims : ∀ V ∈ B, finrank (ZMod 2) V = h) (one : ∀ x ∈ A, ∀ V ∈ B, x ∈ V) :
    let U := span (ZMod 2) (A : Set (Fin n → ZMod 2))
    A.card ≤ 2^(finrank (ZMod 2) U) ∧ B.card ≤ (2^n)^(h - finrank (ZMod 2) U) := by
  classical
  intro U
  let K := ZMod 2
  let X := Fin n → ZMod 2
  let r := finrank K U
  have contain (V : B) : U ≤ V.val := span_le.mpr fun x hx => one x hx V V.property
  have enc (V : B) : ∃ v : Fin (h-r) → X, U ⊔ span K (Set.range v) = V.val := by
    obtain ⟨W,hw,e⟩ := IsModularLattice.exists_disjoint_and_sup_eq (contain V)
    have dim := U.finrank_sup_add_finrank_inf_eq W
    rw [e,hw.eq_bot,finrank_bot,add_zero,dims _ V.property] at dim
    have dw : finrank K W = h-r := by change finrank (ZMod 2) W = h-finrank (ZMod 2) U; omega
    let b := Module.finBasisOfFinrankEq K W dw
    refine ⟨fun i => (b i : X),?_⟩
    have hW := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span,Submodule.map_subtype_top, ← Set.range_comp] at hW
    exact (congrArg (U ⊔ ·) hW).trans e
  choose code hc using enc
  have inj : Function.Injective code := by
    intro V W same; apply Subtype.ext; rw [← hc V, ← hc W,same]
  let : Fintype U := Fintype.ofFinite U
  have ca : Fintype.card U = 2^r := by rw [Module.card_eq_pow_finrank (K := K)]; simp [K,r]
  let embed : A → U := fun x => ⟨x.val,subset_span x.property⟩
  refine ⟨?_,?_⟩
  · rw [← ca]; simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective (α := A) embed (fun x y e =>
      Subtype.ext (show x.val = y.val from congrArg (fun u : U => u.val) e))
  · simpa [X,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective code inj

end MathlibExt.Computability.CommunicationComplexity
