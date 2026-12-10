/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Primitives.PRG.Asymptotic

/-!
# Tests for CSLib's asymptotic PRG security as asymptotic security of the PRG game

* Non-vacuity, with `not_negligibleAdv_const`: the range test of the bit-doubling generator has
  constant advantage `1/2`, so the constant doubling family is not `AsymptoticallySecure` against
  the class that contains exactly its range-test family, and by the equivalence it is not
  `Family.Secure` against that class either. More generally, one admissible family with a constant
  positive advantage rules out `Family.Secure`.
* A positive instance: the identity family has advantage `0`, so it is `AsymptoticallySecure`
  against every adversary family and, by the equivalence, `Family.Secure`.
* CSLib's result that a family stretching by one bit is not `Family.Secure` against all
  adversary families gives the same result for `AsymptoticallySecure`.
* The admissible class passes through unchanged: with no admissible family both notions hold,
  and the class of all adversary families is not empty.
* Nonnegativity of the advantage is needed: the constant `-1` is a negligible advantage, since
  `NegligibleAdv` is a one-sided bound, but it does not decay superpolynomially.
-/

@[expose] public section

namespace Cslib.Crypto.PRGTests.FamilySecure

open Cslib.Crypto.Framework Cslib.Crypto.PRG Filter

/-- The bit-doubling generator `b ↦ (b, b)`. -/
def doubleGen : Generator Bool (Bool × Bool) := ⟨fun b => (b, b)⟩

/-- The doubling generator has two outputs in its range. -/
private theorem doubleGen_range_card : Nat.card (Set.range ⇑doubleGen) = 2 := by
  have hinj : Function.Injective ⇑doubleGen := by
    intro a b h
    exact congrArg Prod.fst h
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The range test of the doubling generator has advantage exactly `1/2`. -/
theorem advantage_doubleGen_rangeAdversary :
    doubleGen.advantage doubleGen.rangeAdversary = 1 / 2 := by
  rw [Generator.advantage_rangeAdversary, doubleGen_range_card]
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  rw [hcard]
  norm_num

/-- **Non-vacuity** (with `not_negligibleAdv_const`): the constant doubling family is not
asymptotically secure against the class that contains exactly its range-test family. -/
theorem not_asymptoticallySecure_doubleGen :
    ¬ AsymptoticallySecure (Adv := fun _ => Adversary (Bool × Bool))
      (fun _ A => doubleGen.advantage A) (fun A => A = fun _ => doubleGen.rangeAdversary) := by
  intro h
  have hneg := h (fun _ => doubleGen.rangeAdversary) rfl
  simp only [advantage_doubleGen_rangeAdversary] at hneg
  exact not_negligibleAdv_const (δ := 1 / 2) (by norm_num) hneg

/-- By the equivalence, the constant doubling family is not `Family.Secure` against that class. -/
theorem not_secure_doubleGen :
    ¬ Family.Secure (fun _ => doubleGen) (fun A => A = fun _ => doubleGen.rangeAdversary) := by
  rw [Family.secure_iff_asymptoticallySecure]
  exact not_asymptoticallySecure_doubleGen

/-- An admissible family with a constant positive advantage rules out `Family.Secure`. -/
theorem not_secure_of_advantage_eq_const {Seed Output : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, Fintype (Output n)] [∀ n, Nonempty (Output n)] (G : Family Seed Output)
    {Admissible : (∀ n, Adversary (Output n)) → Prop} {A : ∀ n, Adversary (Output n)}
    (hA : Admissible A) {δ : ℝ} (hδ : 0 < δ) (h : ∀ n, (G n).advantage (A n) = δ) :
    ¬ G.Secure Admissible := by
  rw [Family.secure_iff_asymptoticallySecure]
  intro hsec
  have hneg := hsec A hA
  simp only [h] at hneg
  exact not_negligibleAdv_const hδ hneg

/-- The identity family on bit strings. -/
def identityFamily : Family (fun n => Fin n → Bool) (fun n => Fin n → Bool) := fun _ => ⟨id⟩

/-- The identity generator has zero advantage against any adversary. -/
private theorem identityFamily_advantage_zero (n : ℕ) (A : Adversary (Fin n → Bool)) :
    (identityFamily n).advantage A = 0 := by
  simp [Generator.advantage, Generator.realExperiment, Generator.idealExperiment,
    Generator.outputDist, identityFamily, PMF.map_id]

/-- The identity family is asymptotically secure against every adversary family. -/
theorem asymptoticallySecure_identityFamily :
    AsymptoticallySecure (fun n A => (identityFamily n).advantage A) (fun _ => True) := by
  intro A _
  simp only [identityFamily_advantage_zero]
  exact negligibleAdv_zero

/-- By the equivalence, the identity family is `Family.Secure` against every adversary family. -/
theorem secure_identityFamily : identityFamily.Secure (fun _ => True) := by
  rw [Family.secure_iff_asymptoticallySecure]
  exact asymptoticallySecure_identityFamily

/-- No family from `n` to `n + 1` bits is asymptotically secure against all adversary families
(CSLib's `Family.not_secure_of_bitstring_stretch`, through the equivalence). -/
theorem not_asymptoticallySecure_of_stretch
    (G : Family (fun n => Fin n → Bool) (fun n => Fin (n + 1) → Bool)) :
    ¬ AsymptoticallySecure (fun n A => (G n).advantage A) (fun _ => True) := by
  intro hsec
  have hG : G.Secure (fun _ => True) := (Family.secure_iff_asymptoticallySecure G _).mpr hsec
  exact G.not_secure_of_bitstring_stretch (Admissible := fun _ => True) trivial
    (Eventually.of_forall fun n => Nat.lt_succ_self n) hG

/-- With no admissible family both notions hold. -/
theorem secure_and_asymptoticallySecure_of_false {Seed Output : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, Fintype (Output n)] [∀ n, Nonempty (Output n)] (G : Family Seed Output) :
    G.Secure (fun _ => False) ∧
      AsymptoticallySecure (fun n A => (G n).advantage A) (fun _ => False) := by
  constructor
  · intro A hA
    exact False.elim hA
  · intro A hA
    exact False.elim hA

/-- Every adversary type is inhabited, so the class of all adversary families is not empty. -/
theorem exists_adversary_family (Output : ℕ → Type*) :
    ∃ A : ∀ n, Adversary (Output n), (fun _ => True) A := by
  exact ⟨fun _ _ => PMF.pure true, trivial⟩

/-- The constant `-1` is a negligible advantage but does not decay superpolynomially, so the
equivalence needs the advantage to be nonnegative. -/
theorem negligibleAdv_neg_one_and_not_superpolynomialDecay :
    NegligibleAdv (fun _ => (-1 : ℝ)) ∧
      ¬ Asymptotics.SuperpolynomialDecay atTop (fun n : ℕ => (n : ℝ)) (fun _ => (-1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact negligibleAdv_zero.mono (ε' := fun _ => -1) fun n => show (-1 : ℝ) ≤ 0 by norm_num
  · intro h
    have h0 := h 0
    norm_num at h0

end Cslib.Crypto.PRGTests.FamilySecure
