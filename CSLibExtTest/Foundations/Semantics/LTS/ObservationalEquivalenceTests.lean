/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Cslib.Foundations.Semantics.LTS.Bisimulation

open scoped Ordinal

namespace Cslib.LTS.ObservationalEquivalenceTests

-- The homogeneous ω stratum is exactly the intersection in the stratification definition.
example {State Label : Type*} (lts : LTS State Label) :
    HomBisimilarityApprox lts ω = ⨅ n : ℕ, (bisimulationStep lts lts)^[n] ⊤ := by
  funext p q
  apply propext
  simpa only [iInf_apply, iInf_Prop_eq, BisimilarityApprox.natCast_eq_iterate] using
    (BisimilarityApprox.omega_iff (lts₁ := lts) (lts₂ := lts) (s₁ := p) (s₂ := q))

/- A step decrements the counter by one, is labelled by the source bit, and can end at
 either bit. -/
private def countdown : LTS (ℕ × Bool) Bool :=
  ⟨fun p i q => p.1 = q.1 + 1 ∧ i = p.2⟩

-- The two states offer different labels, but depth zero ignores all experiments.
example : HomBisimilarityApprox countdown 0 (1, false) (1, true) := BisimilarityApprox.zero

-- At depth one, neither offered label can be matched on the other side.
example : ¬ HomBisimilarityApprox countdown 1 (1, false) (1, true) := by
  intro h
  rw [← zero_add (1 : WithTop Ordinal)] at h
  have step : countdown.Tr (1, false) false (0, false) := ⟨rfl, rfl⟩
  obtain ⟨_, hmatch, _⟩ := BisimilarityApprox.follow_fst h step
  exact Bool.noConfusion hmatch.2

example : ¬ HomBisimilarityApprox countdown 1 (1, true) (1, false) := by
  intro h
  rw [← zero_add (1 : WithTop Ordinal)] at h
  have step : countdown.Tr (1, false) false (0, false) := ⟨rfl, rfl⟩
  obtain ⟨_, hmatch, _⟩ := BisimilarityApprox.follow_snd h step
  exact Bool.noConfusion hmatch.2

-- Counters two and one with the same bit agree on the first step, whichever bit it ends at.
example : HomBisimilarityApprox countdown 1 (2, true) (1, true) := by
  rw [← zero_add (1 : WithTop Ordinal)]
  apply BisimilarityApprox.succ_iff.mpr
  intro i
  exact ⟨fun _ h => ⟨(0, true), ⟨rfl, h.2⟩, BisimilarityApprox.zero⟩,
    fun _ h => ⟨(1, true), ⟨rfl, h.2⟩, BisimilarityApprox.zero⟩⟩

-- After one step the shorter counter is exhausted, but the longer one can step again.
private theorem not_approx_two :
    ¬ HomBisimilarityApprox countdown ((1 : WithTop Ordinal) + 1) (2, true) (1, true) := by
  intro h
  have step : countdown.Tr (2, true) true (1, true) := ⟨rfl, rfl⟩
  obtain ⟨q, hq, hnext⟩ := BisimilarityApprox.follow_fst h step
  have hq0 : q.1 = 0 := Nat.succ.inj hq.1.symm
  rw [← zero_add (1 : WithTop Ordinal)] at hnext
  have step' : countdown.Tr (1, true) true (0, true) := ⟨rfl, rfl⟩
  obtain ⟨q', hq', _⟩ := BisimilarityApprox.follow_fst hnext step'
  exact Nat.succ_ne_zero q'.1 (hq'.1.symm.trans hq0)

-- The ω stratum must reject a pair that fails at even one finite depth.
example : ¬ HomBisimilarityApprox countdown ω (2, true) (1, true) := by
  intro h
  apply not_approx_two
  simpa only [Nat.cast_succ, Nat.cast_zero, zero_add] using
    BisimilarityApprox.omega_iff.mp h (Nat.succ 1)

/- With no labels, two distinct states have no experiments to match. -/
private def unlabelled : LTS Bool Empty := ⟨fun _ i _ => nomatch i⟩

private theorem unlabelled_approx (n : ℕ) : HomBisimilarityApprox unlabelled n false true := by
  cases n with
  | zero => exact BisimilarityApprox.zero
  | succ n =>
      rw [Nat.cast_succ]
      exact BisimilarityApprox.succ_iff.mpr fun i => nomatch i

example : HomBisimilarityApprox unlabelled ω false true :=
  BisimilarityApprox.omega_iff.mpr unlabelled_approx

/- Every natural number is reachable in one step under the single label. -/
private def complete : LTS ℕ Unit := ⟨fun _ _ _ => True⟩

example : ¬ complete.ImageFinite := by
  intro h
  let : Finite (complete.image 0 ()) := h 0 ()
  let : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨n, trivial⟩ : complete.image 0 ())) (fun _ _ heq => congrArg Subtype.val heq)
  exact not_finite ℕ

-- Independently at every depth, a step from either state can be matched using the same target.
private theorem complete_approx (n : ℕ) (p q : ℕ) : HomBisimilarityApprox complete n p q := by
  induction n generalizing p q with
  | zero => exact BisimilarityApprox.zero
  | succ n ih =>
      rw [Nat.cast_succ]
      exact BisimilarityApprox.succ_iff.mpr fun _ =>
        ⟨fun p' _ => ⟨p', trivial, ih p' p'⟩, fun q' _ => ⟨q', trivial, ih q' q'⟩⟩

-- Distinct states can be observationally equivalent without image-finiteness.
example : HomBisimilarityApprox complete ω 0 1 :=
  BisimilarityApprox.omega_iff.mpr fun n => complete_approx n 0 1

end Cslib.LTS.ObservationalEquivalenceTests
