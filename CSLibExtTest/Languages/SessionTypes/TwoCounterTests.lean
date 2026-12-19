/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.SessionTypes.TwoCounter

namespace Cslib.SessionTypes.TwoCounter

open EquationSystem

private abbrev Term := Closed Bool Empty

private def x (a b : ℕ) : Term := .call false a b
private def y (a b : ℕ) : Term := .call true a b
private def receive (b : ℕ) : Term := .message .input .end (y 0 (b + 1))
private def send (a b : ℕ) : Term := .message .output .end (x a (b + 1))

-- The four equations for T_iter, Gay–Poças–Vasconcelos, Example 6.
private def iterTable : EquationTable Bool Empty
  | false, .zero, .any => some (.message .input .end
      (.call true .zero (.succ (.var (.inr ())))))
  | false, .succ, .any => some (.message .output .end
      (.call false (.var (.inl ())) (.succ (.var (.inr ())))))
  | true, .any, .zero => some (.call false (.var (.inl ())) .zero)
  | true, .any, .succ => some (.call true (.succ (.var (.inl ()))) (.var (.inr ())))
  | _, _, _ => none

private theorem iter_match {id : Bool} {a b : ℕ} {p q : Pattern} {t : Term}
    (h : iterTable.matchAt id a b p q = some t) :
    (p, q) = if id then (.any, if b = 0 then .zero else .succ)
      else (if a = 0 then .zero else .succ, .any) := by
  cases id <;> cases p <;> cases q <;> cases a <;> cases b <;>
    simp [EquationTable.matchAt, Pattern.bind, iterTable] at h ⊢

private def iter : EquationSystem Bool Empty where
  table := iterTable
  unique h hu := (iter_match h).trans (iter_match hu).symm

private theorem unfold_x_zero (b : ℕ) : iter.Unfolds (x 0 b) (receive b) :=
  .call (p := .zero) (q := .any) rfl

private theorem unfold_x_succ (a b : ℕ) : iter.Unfolds (x (a + 1) b) (send a b) :=
  .call (p := .succ) (q := .any) rfl

private theorem unfold_y_zero (a : ℕ) : iter.Unfolds (y a 0) (x a 0) :=
  .call (p := .any) (q := .zero) rfl

private theorem unfold_y_succ (a b : ℕ) : iter.Unfolds (y a (b + 1)) (y (a + 1) b) :=
  .call (p := .any) (q := .succ) rfl

private theorem contractive_x (a b : ℕ) : iter.Contractive (x a b) := by
  cases a with
  | zero => exact .unfold (unfold_x_zero b) .message
  | succ a => exact .unfold (unfold_x_succ a b) .message

private theorem contractive_y (a b : ℕ) : iter.Contractive (y a b) := by
  induction b generalizing a with
  | zero => exact .unfold (unfold_y_zero a) (contractive_x a 0)
  | succ b ih => exact .unfold (unfold_y_succ a b) (ih (a + 1))

private inductive IterInvariant : Term → Prop where
  | «end» : IterInvariant .end
  | x (a b : ℕ) : IterInvariant (TwoCounter.x a b)
  | y (a b : ℕ) : IterInvariant (TwoCounter.y a b)
  | receive (b : ℕ) : IterInvariant (TwoCounter.receive b)
  | send (a b : ℕ) : IterInvariant (TwoCounter.send a b)

-- Example 6 is formed even though there is no finite expansion of its message sequence.
example : iter.IsType (x 0 0) := by
  let P : Set Term := {t | IterInvariant t}
  have hP : P ≤ iter.formation P := by
    intro t ht
    change IterInvariant t at ht
    change iter.FormationRule P t
    cases ht with
    | «end» => exact .end
    | x a b =>
      cases a with
      | zero => exact .unfold (unfold_x_zero b) .message (.receive b : IterInvariant _)
      | succ a => exact .unfold (unfold_x_succ a b) .message (.send a b : IterInvariant _)
    | y a b =>
      cases b with
      | zero => exact .unfold (unfold_y_zero a) (contractive_x a 0) (.x a 0 : IterInvariant _)
      | succ b =>
        exact .unfold (unfold_y_succ a b) (contractive_y (a + 1) b)
          (.y (a + 1) b : IterInvariant _)
    | receive b => exact .message (.end : IterInvariant _) (.y 0 (b + 1) : IterInvariant _)
    | send a b => exact .message (.end : IterInvariant _) (.x a (b + 1) : IterInvariant _)
  exact iter.formation.le_gfp hP (show x 0 0 ∈ P from .x 0 0)

private def payload : Term := .message .input .end .end
private def lhs : Term := .message .input payload .end
private def rhs : Term := .message .output payload .end

-- The payload is preserved, not dualized, when the outer message direction flips.
example : iter.Dual lhs rhs := by
  have hPayload : (payload, payload) ∈ iter.equivalence.gfp := by
    let R : Set (Term × Term) := {(.end, .end), (payload, payload)}
    have hR : R ≤ iter.equivalence R := by
      intro pair hp
      change iter.ComparisonRule id R R pair
      change pair = (.end, .end) ∨ pair = (payload, payload) at hp
      rcases hp with rfl | rfl
      · exact .end
      · have hEnd : ((.end, .end) : Term × Term) ∈ R := Or.inl rfl
        exact .message hEnd hEnd
    exact iter.equivalence.le_gfp hR (show (payload, payload) ∈ R from Or.inr rfl)
  let R : Set (Term × Term) := {(.end, .end), (lhs, rhs)}
  have hR : R ≤ iter.duality R := by
    intro pair hp
    change iter.ComparisonRule Polarity.flip iter.equivalence.gfp R pair
    change pair = (.end, .end) ∨ pair = (lhs, rhs) at hp
    rcases hp with rfl | rfl
    · exact .end
    · have hEnd : ((.end, .end) : Term × Term) ∈ R := Or.inl rfl
      exact .message hPayload hEnd
  exact iter.duality.le_gfp hR (show (lhs, rhs) ∈ R from Or.inr rfl)

end Cslib.SessionTypes.TwoCounter
