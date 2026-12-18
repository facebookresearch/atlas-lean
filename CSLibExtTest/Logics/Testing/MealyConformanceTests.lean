/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Testing.MealyConformance
import Mathlib.Algebra.BigOperators.Fin

/-! # Regressions for Mealy-machine conformance testing -/

set_option autoImplicit false

namespace CSLibExtTest.Logics.Testing.MealyConformance

open Cslib.Automata MealyMachine

private def spec : MealyMachine Unit Unit Bool where
  start := ()
  step _ _ := ((), false)

private def suite : Finset (List Unit) := {[()]}

-- Every one-state implementation agreeing on the single input letter
-- produces the same output on every finite word, including the empty word.
private theorem complete_one : spec.MComplete 1 suite := by
  intro n hn impl hpass
  have hstate (s : Fin n) : s = impl.start := by
    apply Fin.ext
    have h₁ := s.isLt
    have h₂ := impl.start.isLt
    omega
  have hw : impl.runOut impl.start [()] = spec.runOut spec.start [()] :=
    hpass [()] (by simp [suite])
  rw [runOut_cons, runOut_cons] at hw
  change [(impl.step impl.start ()).2] = [false] at hw
  have hout := (List.cons.inj hw).1
  intro xs
  change impl.runOut impl.start xs = spec.runOut spec.start xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x
      rw [runOut_cons, runOut_cons, hout, hstate (impl.step impl.start ()).1]
      exact congrArg (List.cons false) ih

-- The completeness guarantee applies to a carrier other than `Fin 1`.
example : spec.Conforms spec :=
  complete_one.conforms_of_passes spec ⟨inferInstance, (Nat.card_of_subsingleton ()).le⟩
    (fun _ _ => rfl)

private def delayed : MealyMachine (Fin 2) Unit Bool where
  start := 0
  step s _ := (1, decide (s = 1))

private theorem delayed_passes : delayed.PassesSuite spec suite := by
  intro xs hx
  have hxs : xs = [()] := Finset.mem_singleton.mp hx
  subst xs
  rfl

-- The same suite is not complete for the two-state fault domain: it misses
-- the second output letter of this implementation.
example : ¬ spec.MComplete 2 suite := by
  intro hc
  have he := hc 2 (by decide) delayed delayed_passes [(), ()]
  change [false, true] = [false, false] at he
  exact (by decide : [false, true] ≠ [false, false]) he

private def infinite : MealyMachine ℕ Unit Bool where
  start := 0
  step n _ := (n + 1, false)

-- A zero `Nat.card` must not let an infinite machine into the fault domain.
example : ¬ infinite.InFaultDomain 1 := by
  intro h
  have hpos : 0 < Nat.card ℕ := Nat.card_pos_iff.mpr ⟨⟨0⟩, h.1⟩
  have hzero : Nat.card ℕ = 0 := Nat.card_eq_zero_of_infinite
  omega

-- The sole input has two possible one-state output tables. A kernel selected from all
-- unary words therefore needs at most two words (a table bound, not a minimum bound).
example : ∃ F : Finset (List Unit), F.card ≤ 2 ∧ spec.MComplete 1 F := by
  obtain ⟨F, _, bound, verdict⟩ := exists_finite_verdict_kernel.{0} spec 1 Set.univ
  refine ⟨F, ?_, ?_⟩
  · simpa [Fin.sum_univ_two, Nat.card_eq_fintype_card] using bound
  · intro n hn impl pass w
    have dom : impl.InFaultDomain 1 := ⟨inferInstance, by simpa only [Nat.card_fin] using hn⟩
    exact ((verdict impl dom).mp pass) w (Set.mem_univ w)

-- An infinite but incomplete suite: every test contains only false letters. The echo
-- implementation agrees on all such words but is distinguished by [true]. A kernel must
-- preserve this passing faulty machine, not merely contain arbitrary distinguishing words.
private def silent : MealyMachine Unit Bool Bool := ⟨fun _ _ => ((), false), ()⟩
private def echoInput : MealyMachine Unit Bool Bool := ⟨fun _ x => ((), x), ()⟩
private def falseOnly : Set (List Bool) := {w | ∀ b ∈ w, b = false}

example : falseOnly.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate n false)
  · intro m n eq; simpa only [List.length_replicate] using congrArg List.length eq
  · intro n b hb; exact List.eq_of_mem_replicate hb

private theorem echoPass (w : List Bool) (h : w ∈ falseOnly) :
    echoInput.transduce w = silent.transduce w := by
  change echoInput.runOut () w = silent.runOut () w
  induction w with
  | nil => rfl
  | cons b w ih =>
    have hb := h b (List.mem_cons_self ..)
    rw [runOut_cons, runOut_cons]; change b :: _ = false :: _
    rw [hb]; exact congrArg (List.cons false) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

example : ∃ F : Finset (List Bool), ↑F ⊆ falseOnly ∧
    echoInput.PassesSuite silent F ∧ ¬ silent.MComplete 1 F := by
  obtain ⟨F, sub, _, verdict⟩ := exists_finite_verdict_kernel.{0} silent 1 falseOnly
  have dom : echoInput.InFaultDomain 1 := ⟨inferInstance, by simp [Nat.card_eq_fintype_card]⟩
  have pass := (verdict echoInput dom).mpr echoPass
  refine ⟨F, sub, pass, fun complete => ?_⟩
  have bad := complete.conforms_of_passes echoInput dom pass [true]
  cases bad

-- With no fixed implementation bound, delaying the first true output defeats *every*
-- finite suite, not just the singleton test used above.
example (F : Finset (List Unit)) : ¬ ∀ m, spec.MComplete m F := by
  have hs (w : List Unit) : spec.transduce w = List.replicate w.length false := by
    change spec.runOut () w = _
    induction w with
    | nil => rfl
    | cons _ w ih => rw [runOut_cons, List.length_cons, List.replicate_succ]; exact congrArg _ ih
  obtain ⟨impl, pass, fail⟩ := exists_late_fault spec hs F
  intro h; exact fail (h _ _ le_rfl impl pass _)

-- Specialize the exact set-valued specification, including its quantification over
-- implementations on arbitrary carriers, and transfer the existing one-state certificate.
example : (stateConformance.{1} spec).val 1 (↑suite : Set (List Unit)) :=
  ((stateConformance.{1} spec).property.2.2.2 1 (by decide) _).mpr
    (fun impl dom pass => complete_one.conforms_of_passes impl dom pass)

end CSLibExtTest.Logics.Testing.MealyConformance
