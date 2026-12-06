/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.GroupTheory.Congruence.Hom

/-!
# Monoid of queue actions

`QueueActionMonoid.run` is the right action of words in the write and read letters on
`Option (List α)`. The letter `Sum.inl a` writes `a` at the rear, and `Sum.inr a` reads
`a` from the front. Here `some []` is the empty queue and `none` is absorbing failure.
`QueueActionMonoid.Agree` compares words on all successful inputs, and
`QueueActionMonoid.ofWord` projects a word to its class in `QueueActionMonoid`.
-/

@[expose] public section

universe u

namespace QueueActionMonoid

variable {α : Type u} [DecidableEq α]

/-- Execute a word from left to right on an optional queue. `Sum.inl a` appends `a`
at the rear; `Sum.inr a` removes `a` from the front if it matches. Reading an empty queue
or a different front letter returns `none`, which all subsequent letters leave unchanged.
`some []` denotes a successful empty queue, distinct from `none`. -/
def run (q : Option (List α)) (w : FreeMonoid (α ⊕ α)) : Option (List α) :=
  w.toList.foldl (fun state letter =>
    match state with
    | none => none
    | some contents =>
      match letter with
      | .inl a => some (contents ++ [a])
      | .inr a =>
        match contents with
        | [] => none
        | b :: tail => if a = b then some tail else none) q

@[simp] theorem run_one (q : Option (List α)) : run q (1 : FreeMonoid (α ⊕ α)) = q := rfl

theorem run_mul (q : Option (List α)) (w v : FreeMonoid (α ⊕ α)) :
    run q (w * v) = run (run q w) v := by
  simp only [run, FreeMonoid.toList_mul, List.foldl_append]

@[simp] theorem run_none (w : FreeMonoid (α ⊕ α)) : run none w = none := by
  unfold run
  induction w.toList with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem run_write (a : α) (q : List α) :
    run (some q) (FreeMonoid.of (Sum.inl a)) = some (q ++ [a]) := rfl

@[simp] theorem run_read_nil (a : α) : run (some []) (FreeMonoid.of (Sum.inr a)) = none := rfl

theorem run_read_cons (a b : α) (q : List α) :
    run (some (b :: q)) (FreeMonoid.of (Sum.inr a)) =
      (if a = b then some q else none) := rfl

/- Agreement on lists is sufficient because both words fix the failure state. -/
def Agree (w v : FreeMonoid (α ⊕ α)) : Prop :=
  ∀ q : List α, run (some q) w = run (some q) v

theorem agree_iff_run_eq {w v : FreeMonoid (α ⊕ α)} :
    Agree w v ↔ (fun q => run q w) = (fun q => run q v) := by
  constructor
  · intro h
    funext q
    cases q with
    | none => simp only [run_none]
    | some q => exact h q
  · intro h q
    exact congrFun h (some q)

/- The multiplication law makes agreement a congruence on words. -/
def actionCon : Con (FreeMonoid (α ⊕ α)) where
  toSetoid :=
    { r := Agree
      iseqv :=
        { refl := fun _ _ => rfl
          symm := fun h q => (h q).symm
          trans := fun h k q => (h q).trans (k q) } }
  mul' {w x y z} h k := by
    change Agree w x at h
    change Agree y z at k
    intro q
    rw [run_mul, run_mul, h q]
    exact congrFun (agree_iff_run_eq.mp k) _

end QueueActionMonoid

/-- The monoid of FIFO queue actions on `α` is the quotient of the free monoid on `α ⊕ α`
by agreement on every input list. The letter `Sum.inl a` writes `a` at the rear, and
`Sum.inr a` reads `a` from the front: it removes the matching letter or enters an absorbing
failure state. Words act from left to right.

A read and a write of distinct letters commute in the quotient. With the same letter,
the empty queue distinguishes the two orders: writing first succeeds and reading first fails.

See Huschenbett, Kuske and Zetzsche, *The monoid of queue actions*, Semigroup Forum 95 (2017),
475–508, [arXiv:1404.5479v1](https://arxiv.org/abs/1404.5479v1), §3, pp. 3–4
(Definition 3.2, Example 3.1 and Lemma 3.3(3)). The paper works over a finite alphabet with at
least two letters, but the construction only needs decidable equality. -/
def QueueActionMonoid (α : Type u) [DecidableEq α] : Type u :=
  (QueueActionMonoid.actionCon (α := α)).Quotient

namespace QueueActionMonoid

variable {α : Type u} [DecidableEq α]

instance : Monoid (QueueActionMonoid α) := Con.monoid (actionCon (α := α))

/- The canonical projection sends a word to its class. -/
def ofWord : FreeMonoid (α ⊕ α) →* QueueActionMonoid α := (actionCon (α := α)).mk'

theorem ofWord_surjective : Function.Surjective (ofWord (α := α)) :=
  Con.mk'_surjective (c := actionCon (α := α))

theorem ofWord_eq_iff {w v : FreeMonoid (α ⊕ α)} : ofWord w = ofWord v ↔ Agree w v :=
  (actionCon (α := α)).eq (a := w) (b := v)

theorem read_write_comm {a c : α} (h : a ≠ c) :
    ofWord (FreeMonoid.of (Sum.inr a) * FreeMonoid.of (Sum.inl c)) =
      ofWord (FreeMonoid.of (Sum.inl c) * FreeMonoid.of (Sum.inr a)) := by
  apply ofWord_eq_iff.mpr
  intro q
  cases q with
  | nil =>
    rw [run_mul, run_mul, run_read_nil, run_none, run_write]
    change none = run (some [c]) (FreeMonoid.of (Sum.inr a))
    rw [run_read_cons, ite_eq_right h]
  | cons b q =>
    simp only [run_mul, run_write, List.cons_append, run_read_cons]
    by_cases hab : a = b
    · simp only [ite_eq_left hab, run_write]
    · simp only [ite_eq_right hab, run_none]

theorem run_write_read_nil (a : α) :
    run (some []) (FreeMonoid.of (Sum.inl a) * FreeMonoid.of (Sum.inr a)) = some [] := by
  rw [run_mul, run_write]
  change run (some [a]) (FreeMonoid.of (Sum.inr a)) = some []
  rw [run_read_cons, ite_eq_left rfl]

theorem run_read_write_nil (a : α) :
    run (some []) (FreeMonoid.of (Sum.inr a) * FreeMonoid.of (Sum.inl a)) = none := by
  rw [run_mul, run_read_nil, run_none]

theorem write_read_ne_read_write (a : α) :
    ofWord (FreeMonoid.of (Sum.inl a) * FreeMonoid.of (Sum.inr a)) ≠
      ofWord (FreeMonoid.of (Sum.inr a) * FreeMonoid.of (Sum.inl a)) := by
  intro h
  have hq := (ofWord_eq_iff.mp h) []
  rw [run_write_read_nil, run_read_write_nil] at hq
  cases hq

end QueueActionMonoid
