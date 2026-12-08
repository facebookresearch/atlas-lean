/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/HOL/Data_Structures/Array_Braun.thy` (Isabelle distribution):
Copyright (c) 1986-2026, University of Cambridge, Technische
Universitaet Muenchen, and contributors. All rights reserved.
Licensed under the BSD license of the Isabelle distribution.
Authors: Tobias Nipkow, with contributions by Thomas Sewell
-/

module

public import Batteries.Data.List.Interleave
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Init

/-!
# List interleaving and its cost

`List.interleave xs ys` (Batteries) interleaves two lists, starting
with the first element of `xs` and then swapping the argument order
at every recursive call, so ordinary list induction does not apply
(`interleave_ind`). The remaining lemmas here (`interleave_getElem?`,
`interleave_replicate`) are the interleave facts the Braun-tree
development needs, plus the cost function `Tsplice` for interleaving.

## Cost model

`Tsplice` counts one unit per call: the nil cases cost one, the cons
case costs one plus the recursive call. `Tsplice_le` bounds it by
`|xs| + |ys| + 1`.

## Reference

Tobias Nipkow (ed.), *Functional Data Structures and Algorithms*
(ACM Books, 2025; text version of July 27, 2026).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace BraunTree

variable {α : Type u}

/-- Induction principle for `List.interleave`: the recursive call swaps
the two lists, so ordinary list induction does not apply. It suffices
to prove the base case `P [] ys` for all `ys`, and the swapped-cons
case `P ys xs → P (x :: xs) ys`. -/
theorem interleave_ind {α : Type u} {P : List α → List α → Prop}
    (hnil : ∀ (ys : List α), P [] ys)
    (hcons : ∀ (x : α) (xs ys : List α), P ys xs → P (x :: xs) ys)
    (xs ys : List α) : P xs ys := by
  have key : ∀ (n : ℕ) (xs ys : List α), xs.length + ys.length = n → P xs ys := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro xs ys hlen
      cases xs with
      | nil => exact hnil ys
      | cons x xs' =>
        apply hcons x xs' ys
        simp only [List.length_cons] at hlen
        exact ih (ys.length + xs'.length) (by omega) ys xs' rfl
  exact key _ xs ys rfl

/-- The `n`-th element of an interleave: elements at even positions come
from `xs`, at odd positions from `ys` (when `|ys| ≤ |xs| ≤ |ys| + 1`). -/
theorem interleave_getElem? {xs ys : List α}
    (h : ys.length ≤ xs.length ∧ xs.length ≤ ys.length + 1) (n : ℕ) :
    (List.interleave xs ys)[n]? = if n % 2 = 0 then xs[n / 2]? else ys[n / 2]? := by
  refine interleave_ind (P := fun xs ys =>
    (ys.length ≤ xs.length ∧ xs.length ≤ ys.length + 1) →
    ∀ n, (List.interleave xs ys)[n]? = if n % 2 = 0 then xs[n / 2]? else ys[n / 2]?) ?_ ?_ xs ys h n
  · intro ys h n
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using h.1)
    subst hy; simp
  · intro x xs ys ih h n
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    have h' : xs.length ≤ ys.length ∧ ys.length ≤ xs.length + 1 := by omega
    cases n with
    | zero => simp
    | succ m =>
      have e : (List.interleave (x :: xs) ys)[m + 1]? = (List.interleave ys xs)[m]? := by
        simp
      rw [e, ih h']
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        have hd : (m + 1) / 2 = m / 2 := by omega
        rw [ite_eq_left hm, ite_eq_right h1, hd]
      · have h1 : (m + 1) % 2 = 0 := by omega
        have hd : (m + 1) / 2 = m / 2 + 1 := by omega
        rw [ite_eq_right hm, ite_eq_left h1, hd, List.getElem?_cons_succ]

/-- Interleaving two constant lists with the same repeated value `x`
is the constant list of `x`s: `List.interleave (List.replicate a x)
(List.replicate b x) = List.replicate (a + b) x`. The same value on
both sides is essential: interleaving `[1, 1]` with `[2, 2]` is not
constant. -/
theorem interleave_replicate {a b : ℕ} (x : α) :
    List.interleave (List.replicate a x) (List.replicate b x) = List.replicate (a + b) x := by
  refine interleave_ind (P := fun xs ys =>
    ∀ (a b : ℕ), xs = List.replicate a x → ys = List.replicate b x →
      List.interleave xs ys = List.replicate (a + b) x) ?_ ?_ _ _ a b rfl rfl
  · intro ys a b h1 h2
    cases a with
    | zero => simp [h2]
    | succ a' => simp at h1
  · intro x0 xs ys ih a b h1 h2
    cases a with
    | zero => simp at h1
    | succ a' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      simp only [List.interleave]
      rw [ih b a' h2 rfl, show a' + 1 + b = (b + a') + 1 from by omega, List.replicate_succ]

/-- `Tsplice xs ys`: running time of `List.interleave xs ys` (1 per call). -/
def Tsplice : List α → List α → ℕ
  | [], _ => 1
  | _ :: xs, ys => 1 + Tsplice ys xs
  termination_by xs ys => xs.length + ys.length
  decreasing_by simp only [List.length_cons]; omega

/-- **(§11.3.2)** Interleaving costs proportionally to the list sizes:
`Tsplice xs ys ≤ |xs| + |ys| + 1`. -/
theorem Tsplice_le (xs ys : List α) : Tsplice xs ys ≤ xs.length + ys.length + 1 := by
  refine interleave_ind (P := fun xs ys =>
    Tsplice xs ys ≤ xs.length + ys.length + 1) ?_ ?_ xs ys
  · intro ys; simp only [Tsplice, List.length_nil]; omega
  · intro x xs ys ih
    simp only [Tsplice, List.length_cons]
    omega

end BraunTree
end Cslib.Algorithms.Lean
