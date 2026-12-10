/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

/-- **Search protocol for wide monotone gates.**
Consider a Boolean circuit of $d$ layers, with a designated output gate and an arbitrary
set of gate names. At every noninput layer each gate is an AND or OR of $k>0$ children;
the child indices are $0,\ldots,k-1$ and are encoded by $b$ bits, where $k\le2^b$.
Every input gate reads an unnegated variable, from an arbitrary variable set. One player
holds an assignment giving output zero and the other holds one giving output one. Starting
at the output, the players can follow one child per layer: at AND the first player sends
the child index, and at OR the second does. The final variable is zero on the first input
and one on the second. Each message is a function only of public information and the sending
player's input. In particular the $d$ messages use $db$ bits, also when subcircuits are shared.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 8, Theorem 8.2 and the following fan-in observation, pp.
98–99. -/
theorem wide_gate_search_protocol {G V : Type*} (k b d : ℕ) (hk : 0 < k) (size : k ≤ 2 ^ b)
    (root : G) (label : G → V) (isAnd : ℕ → G → Bool) (child : ℕ → G → Fin k → G) :
    let eval := fun (x : V → Bool) => Nat.rec (motive := fun _ => G → Bool)
      (fun g => x (label g)) (fun h prev g =>
      if isAnd h g then decide (∀ j, prev (child h g j) = true)
      else decide (∃ j, prev (child h g j) = true))
    ∃ (emit : ℕ → G → (V → Bool) → (Fin b → Bool)) (decode : (Fin b → Bool) → Fin k),
      ∀ x y, eval x d root = false → eval y d root = true →
        let walk := fun h => Nat.rec (motive := fun _ => G → G) (fun g : G => g) (fun t rec g =>
          rec (child t g (decode (emit t g (if isAnd t g then x else y))))) h
        x (label (walk d root)) = false ∧ y (label (walk d root)) = true := by
  classical
  intro eval
  let defaultIdx : Fin k := ⟨0,hk⟩
  let choose (t : ℕ) g (z : V → Bool) :=
    if h : ∃ j, eval z t (child t g j) = !(isAnd t g) then h.choose else defaultIdx
  obtain ⟨enc⟩ : Nonempty (Fin k ↪ (Fin b → Bool)) := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_fun] using size)
  let dec word := if h : ∃ i, enc i = word then h.choose else defaultIdx
  have inv i : dec (enc i) = i := by
    dsimp [dec]; split
    · rename_i h; exact enc.injective h.choose_spec
    · rename_i h; exact (h ⟨i,rfl⟩).elim
  refine ⟨fun t g z => enc (choose t g z),dec,?_⟩; intro x y hx hy walk
  have go (t : ℕ) (g : G) (a : eval x t g = false) (v : eval y t g = true) :
      x (label (walk t g)) = false ∧ y (label (walk t g)) = true := by
    induction t generalizing g with
    | zero => exact ⟨a,v⟩
    | succ t ih =>
      change (if isAnd t g then decide (∀ j, eval x t (child t g j) = true)
        else decide (∃ j, eval x t (child t g j) = true)) = false at a
      change (if isAnd t g then decide (∀ j, eval y t (child t g j) = true)
        else decide (∃ j, eval y t (child t g j) = true)) = true at v
      change x (label (walk t (child t g (dec (enc _))))) = false ∧
        y (label (walk t (child t g (dec (enc _))))) = true
      simp only [inv]; cases e : isAnd t g
      · simp only [e, Bool.false_eq_true,ite_false,decide_eq_false_iff_not,not_exists,
          Bool.not_eq_true,decide_eq_true_eq] at a v ⊢
        have ex : ∃ j, eval y t (child t g j) = !(isAnd t g) := by simpa [e] using v
        simp only [choose,dite_eq_left ex]; apply ih
        · simpa using a _
        · simpa only [e,Bool.not_false] using ex.choose_spec
      · simp only [e,ite_true,decide_eq_false_iff_not,not_forall,Bool.not_eq_true,
          decide_eq_true_eq] at a v ⊢
        have ex : ∃ j, eval x t (child t g j) = !(isAnd t g) := by simpa [e] using a
        simp only [choose,dite_eq_left ex]; apply ih
        · simpa only [e,Bool.not_true] using ex.choose_spec
        · exact v _
  exact go d root hx hy

end MathlibExt.Computability.CommunicationComplexity
