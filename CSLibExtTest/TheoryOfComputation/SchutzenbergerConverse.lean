/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.SchutzenbergerConverse

/-!
# Tests for Schützenberger's theorem

The full equivalence and a two-letter singleton language, with aperiodicity established
by a bound on the length of contextual powers.

Source: Schützenberger, "On finite monoids having only trivial subgroups",
Information and Control 8 (1965), 190-194.
Source: Pin, "Mathematical Foundations of Automata Theory", Chapter X, Theorem X.2.1.
-/

namespace CSLibExtTest.TheoryOfComputation.SchutzenbergerConverse

open scoped Computability
open Cslib.Language Cslib.Language.SchutzenbergerConverseWanted

private theorem schutzenberger_iff {Symbol : Type} [Finite Symbol] (L : Language Symbol) :
    IsStarFree L ↔ L.IsRegular ∧ IsAperiodic (SyntacticMonoid L) :=
  ⟨fun h ↦ ⟨h.isRegular, h.aperiodic_syntacticMonoid⟩,
    fun ⟨hL, hM⟩ ↦ schutzenberger_converse hL hM⟩

private abbrev pairLanguage : Language Bool :=
  ({[true]} : Language Bool) * {[false]}

private theorem pair_aperiodic : IsAperiodic (SyntacticMonoid pairLanguage) := by
  intro q
  obtain ⟨x, rfl⟩ := syntacticMorphism_surjective pairLanguage q
  by_cases h0 : FreeMonoid.toList x = []
  · have hx : x = 1 := by
      apply FreeMonoid.ext
      exact h0
    exact ⟨0, by simp [hx]⟩
  · refine ⟨3, ?_⟩
    apply pow_eq_of_syntacticRel
    intro u v
    have hdead (k : ℕ) (hk : 3 ≤ k) :
        FreeMonoid.toList (u * x ^ k * v) ∉ pairLanguage := by
      intro hw
      obtain ⟨p, hp, z, hz, heq⟩ := Language.mem_mul.mp hw
      have hp' : p = [true] := hp
      have hz' : z = [false] := hz
      have hlen := congrArg List.length heq
      simp only [hp', hz', List.length_append, List.length_singleton,
        FreeMonoid.toList_mul, length_toList_pow] at hlen
      have hpos : 1 ≤ (FreeMonoid.toList x).length := by
        have hn : (FreeMonoid.toList x).length ≠ 0 :=
          fun h ↦ h0 (List.length_eq_zero_iff.mp h)
        omega
      have hmul := Nat.mul_le_mul_left k hpos
      simp only [Nat.mul_one] at hmul
      omega
    exact ⟨fun h ↦ (hdead 4 (by decide) h).elim, fun h ↦ (hdead 3 (by decide) h).elim⟩

private theorem pair_starFree : IsStarFree pairLanguage :=
  schutzenberger_converse (Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.char true) (Cslib.Language.IsRegular.char false)) pair_aperiodic

end CSLibExtTest.TheoryOfComputation.SchutzenbergerConverse
