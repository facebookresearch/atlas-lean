/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Search
import Mathlib.Tactic.NormNum

/-!
# Tests for the exact payment-free search

A one-agent table with two types and two outcomes: outcome `1` is worth `2` to type `0` and `1` to
type `1`; outcome `0` is worth `0`. Without a participation constraint (as in Conitzer and
Sandholm) a truthful map exists; a course-added outside option of `3` rules every map out.
-/

open Convexity MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Search

private abbrev Ty (_ : Unit) := Fin 2

private def noIR : RationalTable Ty (Fin 2) where
  prior _ := 1 / 2
  allow _ _ := true
  value _ t o := if o = 1 then (if t = 0 then 2 else 1) else 0
  outside := none
  score _ o := if o = 1 then 1 else 0

private def highOutside : RationalTable Ty (Fin 2) := { noIR with outside := some fun _ _ ↦ 3 }

private def blocked : RationalTable Ty (Fin 2) := { noIR with allow := fun _ _ ↦ false }

example : noIR.searchPaymentFree 1 = true := by decide +kernel

example : noIR.optPaymentFree = ((1 : ℚ) : WithBot ℚ) := by decide +kernel

example : highOutside.searchPaymentFree (-100) = false := by decide +kernel

example : highOutside.optPaymentFree = ⊥ := by decide +kernel

example : blocked.optPaymentFree = ⊥ := by decide +kernel

/-- The rational verdict transfers to the real semantics under any matching normalized prior. -/
example (p : StdSimplex ℝ (Reports Ty)) (hp : ∀ r, p.weights r = highOutside.prior r)
    (w : Reports Ty → Unit → ℝ) :
    ¬ ∃ f, IsBinary f ∧ IsPaymentFree f ∧
      Feasible highOutside.allowR highOutside.valueR highOutside.outsideR f ∧
        ((-100 : ℚ) : ℝ) ≤ objective p highOutside.scoreR w f := by
  rw [← highOutside.searchPaymentFree_eq_true_iff_binary _ p hp w]
  decide +kernel

/-- No outside option imposes no participation constraint. -/
example (v : ∀ _ : Unit, Ty () → Fin 2 → ℝ) (f : Rule Ty (Fin 2)) : ParticipatesAt v none f :=
  participatesAt_none v f

/-- The zero outside option is the foundation's participation predicate. -/
example (v : ∀ _ : Unit, Ty () → Fin 2 → ℝ) (f : Rule Ty (Fin 2)) :
    ParticipatesAt v (some 0) f ↔ Participates v f :=
  participatesAt_some_zero_iff v f

/-- The even lottery over two outcomes is not binary. -/
example : ¬ ∀ o, (StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)).weights o = 0 ∨
    (StdSimplex.duple (0 : Fin 2) 1 (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)).weights o = 1 := by
  intro h
  rcases h 0 with h0 | h0 <;> simp at h0

/-- A Dirac rule with nonzero charges is binary but not payment-free. -/
example : IsBinary (diracRule (fun _ ↦ (1 : Fin 2)) (fun _ _ ↦ 1) : Rule Ty (Fin 2)) ∧
    ¬ IsPaymentFree (diracRule (fun _ ↦ (1 : Fin 2)) (fun _ _ ↦ 1) : Rule Ty (Fin 2)) :=
  ⟨isBinary_diracRule _ _, fun h ↦ by simpa [diracRule] using h (fun _ ↦ 0) ()⟩

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Search
