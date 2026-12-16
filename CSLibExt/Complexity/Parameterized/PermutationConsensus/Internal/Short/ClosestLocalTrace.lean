/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Basic

/-! # Closest Local Trace -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

variable {α : Type*}

-- A position set owns a collection of local moves. A move in a different
-- support component fixes it pointwise, so deleting that move is harmless.
private lemma maps_into_of_fixes_outside (p : Perm α) (S : Set α)
    (hp : ∀ x ∉ S, p x = x) {x : α} (hx : x ∈ S) : p x ∈ S := by
  classical
  by_contra h
  have hx' : p (p x) = p x := hp (p x) h
  apply h
  rw [p.injective hx']
  exact hx

private lemma prod_maps_into (ps : List (Perm α)) (S : Set α)
    (hp : ∀ p ∈ ps, ∀ x ∈ S, p x ∈ S) {x : α} (hx : x ∈ S) : ps.prod x ∈ S := by
  induction ps with
  | nil => exact hx
  | cons a ps ih =>
    exact hp a List.mem_cons_self _ (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))

-- For each discarded move, S is fixed pointwise. For each kept move, the
-- complement is fixed pointwise. The selected subtrace agrees with the
-- original trace on S and fixes every position outside S.
lemma prod_filter_eq_on_components (ps : List (Perm α)) (S : Set α) (keep : Perm α → Bool)
    (hin : ∀ p ∈ ps, keep p = false → ∀ x ∈ S, p x = x)
    (hout : ∀ p ∈ ps, keep p = true → ∀ x ∉ S, p x = x) :
    (∀ x ∈ S, (ps.filter keep).prod x = ps.prod x) ∧
      (∀ x ∉ S, (ps.filter keep).prod x = x) := by
  induction ps with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons a ps ih =>
    have htailin p hp := hin p (List.mem_cons_of_mem a hp)
    have htailout p hp := hout p (List.mem_cons_of_mem a hp)
    obtain ⟨hi,ho⟩ := ih htailin htailout
    cases h : keep a with
    | true =>
      simp only [List.filter_cons, h, ite_true, List.prod_cons, mul_apply]
      exact ⟨fun x hx => congrArg a (hi x hx), fun x hx =>
        (congrArg a (ho x hx)).trans (hout a List.mem_cons_self h x hx)⟩
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.prod_cons, mul_apply]
      refine ⟨fun x hx => (hi x hx).trans ?_, ho⟩
      have hp (p) (hmem : p ∈ ps) (z) (hz : z ∈ S) : p z ∈ S := by
        cases he : keep p with
        | false => rw [htailin p hmem he z hz]; exact hz
        | true => exact maps_into_of_fixes_outside p S (htailout p hmem he) hz
      exact (hin a List.mem_cons_self h _ (prod_maps_into ps S hp hx)).symm

end Cslib.Complexity.PermutationConsensus.ClosestSearch
