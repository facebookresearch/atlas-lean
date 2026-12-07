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
Sandholm) a truthful map exists; requiring an outside option of `3` rules every map out.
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

/-- Report identity: type `0` gets outcome `0`, while reporting `1` gets outcome `1`. -/
private def identityMap : Reports Ty → Fin 2 := fun r => r ()

/-- In `noIR`, type `0` strictly gains `2` by reporting `1` at the identity map. All outcomes
are allowed and there is no participation condition, so this rejection isolates IC. -/
example :
    noIR.value () 0 (identityMap (Function.update (fun _ => 0) () 1)) =
      noIR.value () 0 (identityMap (fun _ => 0)) + 2 ∧
    noIR.value () 0 (identityMap (fun _ => 0)) <
      noIR.value () 0 (identityMap (Function.update (fun _ => 0) () 1)) ∧
    ¬ noIR.IsFeasibleMap identityMap := by
  decide +kernel

example : blocked.searchPaymentFree (-100) = false := by decide +kernel

/-- One allowed outcome, zero values and scores `(1, 0)` under weights `(3/4, 1/4)`. -/
private def skewed : RationalTable Ty (Fin 1) where
  prior r := if r () = 0 then 3 / 4 else 1 / 4
  allow _ _ := true
  value _ _ _ := 0
  outside := none
  score r _ := if r () = 0 then 1 else 0

private def swapped : RationalTable Ty (Fin 1) :=
  { skewed with prior := fun r => if r () = 0 then 1 / 4 else 3 / 4 }

/-- Merely swapping the normalized weights changes the answer on this actual singleton-outcome
input: `3/4` reaches `1/2`, whereas `1/4` does not. -/
example : skewed.searchPaymentFree (1 / 2) = true ∧
    swapped.searchPaymentFree (1 / 2) = false := by
  decide +kernel

private noncomputable def swappedPrior : StdSimplex ℝ (Reports Ty) :=
  swapped.priorR (by decide +kernel) (by decide +kernel)

private theorem swappedPrior_matches : ∀ r, swappedPrior.weights r = (swapped.prior r : ℝ) := by
  intro r
  exact swapped.priorR_weights (by decide +kernel) (by decide +kernel) r

/-- The swapped prior is normalized but fails pointwise agreement with the original table. -/
example : ¬ (∀ r, swappedPrior.weights r = (skewed.prior r : ℝ)) := by
  intro h
  have h0 := h (fun _ => 0)
  rw [swappedPrior_matches] at h0
  norm_num [swapped, skewed] at h0

example : objective swappedPrior skewed.scoreR 0 (diracRule (fun _ => 0) 0) = (1 / 4 : ℝ) := by
  change objective swappedPrior swapped.scoreR 0 (diracRule (fun _ => 0) 0) = (1 / 4 : ℝ)
  rw [← swapped.mapValue_cast swappedPrior swappedPrior_matches 0 (fun _ => 0)]
  have hq : swapped.mapValue (fun _ => 0) = (1 / 4 : ℚ) := by decide +kernel
  rw [hq]
  norm_num

/-- Without changing any correctness hypothesis, the theorem applied to the swapped table
rules out every real binary payment-free witness at `1/2` under its matching prior. Since only
weights differ, this is the original table's feasibility and score with the wrong real prior. -/
example : ¬ ∃ f : Rule Ty (Fin 1), IsBinary f ∧ IsPaymentFree f ∧
    Feasible skewed.allowR skewed.valueR skewed.outsideR f ∧
      (1 / 2 : ℝ) ≤ objective swappedPrior skewed.scoreR 0 f := by
  have h : ¬ ∃ f : Rule Ty (Fin 1), IsBinary f ∧ IsPaymentFree f ∧
      Feasible swapped.allowR swapped.valueR swapped.outsideR f ∧
        ((1 / 2 : ℚ) : ℝ) ≤ objective swappedPrior swapped.scoreR 0 f := by
    rw [← swapped.searchPaymentFree_eq_true_iff_binary (1 / 2) swappedPrior
      swappedPrior_matches 0]
    decide +kernel
  norm_num at h
  rintro ⟨f, hb, hpf, hf, hk⟩
  exact (not_le.mpr (h f hb hpf hf)) hk

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.Search
