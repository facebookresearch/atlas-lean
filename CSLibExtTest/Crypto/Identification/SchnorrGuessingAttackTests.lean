/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SchnorrGuessingAttack

/-!
# Tests for the guessing impersonator against Schnorr identification

**A small group.** In `ZMod 5` written multiplicatively, with generator `g = ofAdd 1` and the two
challenges `C = {1, 2}`, the guessing impersonator's conversation is accepting on the guessed
challenge and rejected on the other one for the public key `g ^ 3`. Its success probability is
exactly `1 / 2 = 1 / |C|` against `g ^ 3`, so the bound is attained, `1` against the public key
`1`, and `3 / 5 = 1 / 5 + (4 / 5) (1 / 2)` in the direct-attack game.

**Families.** With one challenge (`k = 0`), `2 ^ (-(k n * n)) = 1` is not negligible, so no class
of admissible families that contains the guessing impersonators is secure. With the challenge sets
`ZMod (2 ^ n)` (`k = 1`) the guessing impersonator succeeds with probability at least `2 ^ (-n)`.
-/

@[expose] public section

namespace Cslib.Crypto.SchnorrGuessingAttackTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.Identification.Schnorr
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

/-- Drawing `a` and then `b` uniformly is drawing the pair `(a, b)` uniformly. -/
theorem bind_map_uniform {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map (f a)) =
      (uniformOfFintype (α × β)).map fun p => f p.1 p.2 := by
  rw [← uniformOfFintype_prod α β, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

/-! ### A small group -/

/-- `ZMod 5`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- The generator `ofAdd 1`. -/
abbrev g : G5 := Multiplicative.ofAdd 1

/-- Two challenges. -/
abbrev C : Finset (ZMod 5) := {1, 2}

instance : Nonempty C := ⟨⟨1, by decide⟩⟩

theorem card_C : C.card = 2 := by decide

/-- The public key `g ^ 3`. -/
abbrev y : G5 := gpow g (3 : ZMod 5)

/-- The coins: the guess `2` and the answer `4`. -/
abbrev ω : C × ZMod 5 := (⟨2, by decide⟩, 4)

/-- On the guessed challenge `2`, the conversation is accepting. -/
example : Accepts g y ((guessingImpersonator g C).commit y ω) 2
    ((guessingImpersonator g C).respond y ω 2) :=
  accepts_guessingImpersonator g y C ω

/-- On the challenge `1`, it is rejected. -/
example : ¬ Accepts g y ((guessingImpersonator g C).commit y ω) 1
    ((guessingImpersonator g C).respond y ω 1) := by
  decide

/-- Against the public key `g ^ 3`, the guessing impersonator succeeds with probability exactly
`1 / |C| = 1 / 2`: it succeeds on 10 of the 20 pairs of coins and challenge. -/
theorem winProb_impersonationAttempt_y :
    winProb (impersonationAttempt g C (guessingImpersonator g C) y) = 1 / 2 := by
  rw [impersonationAttempt, winProb_map_uniform]
  have h : (univ.filter fun sc : (C × ZMod 5) × C =>
      decide (Accepts g y ((guessingImpersonator g C).commit y sc.1) sc.2
        ((guessingImpersonator g C).respond y sc.1 sc.2)) = true).card = 10 := by
    decide
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_coe, card_C]
  norm_num

/-- Against the public key `1`, it always succeeds. -/
theorem winProb_impersonationAttempt_one :
    winProb (impersonationAttempt g C (guessingImpersonator g C) 1) = 1 := by
  rw [impersonationAttempt, winProb_map_uniform]
  have h : (univ.filter fun sc : (C × ZMod 5) × C =>
      decide (Accepts g 1 ((guessingImpersonator g C).commit 1 sc.1) sc.2
        ((guessingImpersonator g C).respond 1 sc.1 sc.2)) = true).card = 20 := by
    decide
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_coe, card_C]
  norm_num

/-- In the direct-attack game it succeeds with probability `3 / 5`: on 60 of the 100 tuples of
secret key, coins and challenge. -/
theorem winProb_impersonationGame :
    winProb (impersonationGame g C (guessingImpersonator g C)) = 3 / 5 := by
  rw [impersonationGame]
  simp only [impersonationAttempt]
  rw [bind_map_uniform, winProb_map_uniform]
  have h : (univ.filter fun p : ZMod 5 × (C × ZMod 5) × C =>
      decide (Accepts g (gpow g p.1) ((guessingImpersonator g C).commit (gpow g p.1) p.2.1) p.2.2
        ((guessingImpersonator g C).respond (gpow g p.1) p.2.1 p.2.2)) = true).card = 60 := by
    decide
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_coe, card_C]
  norm_num

/-- The bound `1 / |C|` in the game. -/
example : 1 / (2 : ℝ) ≤ winProb (impersonationGame g C (guessingImpersonator g C)) := by
  simpa [card_C] using inv_card_le_winProb_impersonationGame g C

/-! ### Families -/

/-- One challenge. -/
abbrev C₁ : Finset (ZMod 5) := {1}

instance : Nonempty C₁ := ⟨⟨1, by decide⟩⟩

/-- With one challenge for every `n` (`k = 0`), the protocol is secure against direct attacks for
no class of admissible families that contains the guessing impersonators. -/
example (Adm : ((n : ℕ) → ImpersonationAdversary G5 5 (C₁ × ZMod 5)) → Prop)
    (hA : Adm fun _ => guessingImpersonator g C₁) :
    ¬ AsymptoticallySecure
      (fun _ (A : ImpersonationAdversary G5 5 (C₁ × ZMod 5)) =>
        winProb (impersonationGame g C₁ A)) Adm := by
  intro hsec
  have h := (guessing_impersonator_succeeds (G := fun _ => G5) (q := fun _ => 5) (fun _ => g)
    (fun _ => C₁) (fun _ => 0) fun _ => by simp).2.2 Adm hA hsec
  simp only [zero_mul, pow_zero, div_one] at h
  exact not_negligibleAdv_const one_pos h

/-- `ZMod (2 ^ n)`, written multiplicatively. -/
abbrev GPow (n : ℕ) := Multiplicative (ZMod (2 ^ n))

/-- Every residue is a challenge: `2 ^ (1 * n)` challenges. -/
abbrev CPow (n : ℕ) : Finset (ZMod (2 ^ n)) := univ

instance (n : ℕ) : Nonempty (CPow n) := ⟨⟨0, mem_univ _⟩⟩

/-- With `2 ^ n` challenges, the guessing impersonator succeeds with probability at least
`2 ^ (-n)` in the direct-attack game. -/
example (n : ℕ) : 1 / (2 : ℝ) ^ (1 * n) ≤
    winProb (impersonationGame (Multiplicative.ofAdd 1 : GPow n) (CPow n)
      (guessingImpersonator (Multiplicative.ofAdd 1 : GPow n) (CPow n))) :=
  (guessing_impersonator_succeeds (G := GPow) (fun n => Multiplicative.ofAdd 1) CPow
    (fun _ => 1) fun n => by simp).2.1 n

end Cslib.Crypto.SchnorrGuessingAttackTests
