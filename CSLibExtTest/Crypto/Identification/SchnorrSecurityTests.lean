/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SchnorrSecurity
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the security of Schnorr identification

**A small group.** In `ZMod 5` written multiplicatively, with generator `g = ofAdd 1` and the two
challenges `C = {1, 2}`:
* `winner` knows discrete logarithms, commits to `1` and answers `c x`; it always wins the
  direct-attack game, so the rewinding algorithm made from it has discrete-logarithm advantage at
  least `1 - 1 / 2`; its exact advantage is `3 / 5`;
* `guesser` commits to the simulated commitment for the challenge `1` and wins with probability
  `3 / 5 = 1 / 5 + (4 / 5) (1 / 2)`, at least `1 / |C|`;
* the honest and simulated conversations have the same law, and `replayer`, which replays the
  conversation it saw, wins the eavesdropping game with probability `3 / 5`, as often as the
  impersonator that replays a simulated conversation.

**A family.** For primes `qFam n ≥ n ^ n` and the challenge sets `ZMod (qFam n)`, `1 / |C n|` is
negligible, and the asymptotic clauses of `secure_against_direct_attacks` apply with the classes
of families whose rewinding algorithms have negligible discrete-logarithm advantage: their
hypotheses can all hold.
-/

@[expose] public section

namespace Cslib.Crypto.SchnorrSecurityTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
  Cslib.Crypto.Identification.Schnorr
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

/-- A game that draws `a` and then `b` uniformly is a test on a uniform pair. -/
theorem bind_map_uniform {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → Bool) :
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

/-- The generator. -/
abbrev g : G5 := Multiplicative.ofAdd 1

theorem g_pow : g ^ 5 = 1 := by decide

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Two challenges. -/
abbrev C : Finset (ZMod 5) := {1, 2}

instance : Nonempty C := ⟨⟨1, by decide⟩⟩

theorem card_C : C.card = 2 := by decide

/-! ### An adversary that knows discrete logarithms -/

/-- In this group the discrete logarithm of `y` is `Multiplicative.toAdd y`. This impersonator
commits to `1 = g ^ 0` and answers `c x` for the logarithm `x` of the public key, so it always
wins. -/
def winner : Impersonator G5 5 Unit where
  commit _ _ := 1
  respond y _ c := c * Multiplicative.toAdd y

theorem directAttackWins_winner : ∀ ω c, directAttackWins g_pow winner ω c = true := by
  decide

theorem winProb_directAttackGame_winner : winProb (directAttackGame g_pow C winner) = 1 := by
  rw [directAttackGame, bind_map_uniform, winProb_map_uniform]
  simp only [directAttackWins_winner, filter_true, card_univ]
  have : (0 : ℝ) < Fintype.card ((ZMod 5 × Unit) × C) := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The rewinding algorithm made from `winner` solves the discrete logarithm with advantage at
least `1 ^ 2 - 1 / 2`. -/
example : (1 : ℝ) / 2 ≤ dlogAdvantage 5 g (rewindSolver C winner) := by
  have h := sq_sub_div_card_le_dlogAdvantage_rewindSolver g_pow C winner
  rw [winProb_directAttackGame_winner, card_C] at h
  norm_num at h ⊢
  linarith

/-- Its exact advantage is `3 / 5`: it finds `x` when the two challenges differ, and otherwise
outputs `0`, which is right only for `x = 0`. -/
theorem dlogAdvantage_rewindSolver_winner :
    dlogAdvantage 5 g (rewindSolver C winner) = 3 / 5 := by
  rw [dlogAdvantage, dlogGame, winProb_map_uniform]
  have h : (univ.filter fun ω : ZMod 5 × Unit × C × C =>
      decide (gpow g (rewindSolver C winner (gpow g ω.1) ω.2) = gpow g ω.1) = true).card = 12 := by
    decide +kernel
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_unit, Fintype.card_coe, card_C]
  norm_num

/-! ### An adversary that bets on a challenge -/

/-- This impersonator commits to the simulated commitment `g ^ 0 * (y ^ 1)⁻¹ = y⁻¹` for the
challenge `1`, and answers `0`. It wins when the challenge is `1`, and always on the public key
`1`, so its advantage is `1 / 5 + (4 / 5) (1 / 2)`: it is at least `1 / N`, whence the need for a
large challenge set. -/
def guesser : Impersonator G5 5 Unit where
  commit y _ := y⁻¹
  respond _ _ _ := 0

theorem winProb_directAttackGame_guesser : winProb (directAttackGame g_pow C guesser) = 3 / 5 := by
  rw [directAttackGame, bind_map_uniform, winProb_map_uniform]
  have h : (univ.filter fun p : (ZMod 5 × Unit) × C =>
      directAttackWins g_pow guesser p.1 p.2 = true).card = 6 := by
    decide
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_unit, Fintype.card_coe, card_C]
  norm_num

/-! ### Honest-verifier zero knowledge and an eavesdropper -/

example (x : ZMod 5) :
    (uniformOfFintype (ZMod 5 × C)).map (fun kc => honestTranscript g x (kc.1, kc.2)) =
      (uniformOfFintype (C × ZMod 5)).map fun cs => simTranscript g (gpow g x) (cs.1, cs.2) :=
  map_honestTranscript_eq_map_simTranscript g_pow C x

/-- This eavesdropper replays the one conversation `(I, c₁, z)` it saw. It wins when the
challenge is `c₁`, and always on the public key `1`. -/
def replayer : Eavesdropper G5 5 1 Unit where
  commit _ T _ := (T 0).1
  respond _ T _ _ := (T 0).2.2

/-- It wins as often as the impersonator that replays a simulated conversation. -/
example : eavesdropGame g_pow C replayer =
    directAttackGame g_pow C (replayer.toImpersonator g C) :=
  eavesdropGame_eq_directAttackGame g_pow C replayer

theorem winProb_eavesdropGame_replayer : winProb (eavesdropGame g_pow C replayer) = 3 / 5 := by
  rw [eavesdropGame, bind_map_uniform, winProb_map_uniform]
  have h : (univ.filter fun p : (ZMod 5 × Unit × (Fin 1 → ZMod 5 × C)) × C =>
      eavesdropWins g_pow C replayer p.1 p.2 = true).card = 60 := by
    decide
  rw [h]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_unit, Fintype.card_pi, Fintype.card_coe,
    card_C]
  norm_num

/-! ### A family with superpolynomial challenge sets -/

/-- A prime at least `n ^ n`. -/
noncomputable def qFam (n : ℕ) : ℕ := (Nat.exists_infinite_primes (n ^ n)).choose

theorem le_qFam (n : ℕ) : n ^ n ≤ qFam n := (Nat.exists_infinite_primes (n ^ n)).choose_spec.1

instance (n : ℕ) : Fact (qFam n).Prime := ⟨(Nat.exists_infinite_primes (n ^ n)).choose_spec.2⟩

/-- `ZMod (qFam n)`, written multiplicatively. -/
abbrev GFam (n : ℕ) := Multiplicative (ZMod (qFam n))

/-- The generator `ofAdd 1`. -/
noncomputable abbrev gFam (n : ℕ) : GFam n := Multiplicative.ofAdd 1

theorem gFam_pow (n : ℕ) : gFam n ^ qFam n = 1 := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- Every residue is a challenge. -/
noncomputable abbrev CFam (n : ℕ) : Finset (ZMod (qFam n)) := univ

instance (n : ℕ) : Nonempty (CFam n) := ⟨⟨0, mem_univ _⟩⟩

theorem negligibleAdv_one_div_card : NegligibleAdv fun n => 1 / ((CFam n).card : ℝ) := by
  refine NegligibleAdv.of_eventually_le fun c => ⟨c + 1, fun n hn => ?_⟩
  rw [card_univ, ZMod.card]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  apply one_div_le_one_div_of_le (pow_pos (by linarith) c)
  calc (n : ℝ) ^ c ≤ (n : ℝ) ^ n := pow_le_pow_right₀ h1 (by omega)
    _ ≤ qFam n := by exact_mod_cast le_qFam n

/-- Security against direct attacks for this family: a family of impersonators whose rewinding
algorithms have negligible discrete-logarithm advantage has negligible advantage. -/
example {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (A : (n : ℕ) → Impersonator (GFam n) (qFam n) (S n))
    (hA : NegligibleAdv fun n =>
      dlogAdvantage (qFam n) (gFam n) (rewindSolver (CFam n) (A n))) :
    NegligibleAdv fun n => winProb (directAttackGame (gFam_pow n) (CFam n) (A n)) :=
  (secure_against_direct_attacks gFam_pow CFam S 0).2.1
    (fun A => NegligibleAdv fun n =>
      dlogAdvantage (qFam n) (gFam n) (rewindSolver (CFam n) (A n)))
    (fun B => NegligibleAdv fun n => dlogAdvantage (qFam n) (gFam n) (B n))
    (fun _ h => h) (fun _ h => h) negligibleAdv_one_div_card A hA

/-- Security against eavesdropping attacks for this family, in the same way. -/
example {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] (Q : ℕ → ℕ)
    (A : (n : ℕ) → Eavesdropper (GFam n) (qFam n) (Q n) (S n))
    (hA : NegligibleAdv fun n => dlogAdvantage (qFam n) (gFam n)
      (rewindSolver (CFam n) ((A n).toImpersonator (gFam n) (CFam n)))) :
    NegligibleAdv fun n => winProb (eavesdropGame (gFam_pow n) (CFam n) (A n)) :=
  (secure_against_direct_attacks gFam_pow CFam S Q).2.2.2
    (fun A => NegligibleAdv fun n => dlogAdvantage (qFam n) (gFam n)
      (rewindSolver (CFam n) ((A n).toImpersonator (gFam n) (CFam n))))
    (fun B => NegligibleAdv fun n => dlogAdvantage (qFam n) (gFam n) (B n))
    (fun _ h => h) (fun _ h => h) negligibleAdv_one_div_card A hA

end Cslib.Crypto.SchnorrSecurityTests
