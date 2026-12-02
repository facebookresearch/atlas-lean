/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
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

**The security hypothesis can hold.** In `ZMod p` written multiplicatively, for primes
`p ≥ 2 ^ (n * n)` and the `2 ^ (n * n)` challenges `0, …, 2 ^ (n * n) - 1` (`k n = n`), the guessing
impersonator succeeds against a public key `g ^ x` with `x ≠ 0` only on its guess, so its advantage
is at most `1 / |C| + 1 / p ≤ 2 / 2 ^ (n * n)`, which is negligible. The class whose only family is
that of the guessing impersonators is then secure, so the hypotheses of the security clause of
`guessing_impersonator_succeeds` hold together.
-/

@[expose] public section

namespace Cslib.Crypto.SchnorrGuessingAttackTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.Identification.Schnorr
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_prod)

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

/-! ### A family in which the security hypothesis holds -/

/-- The guessing impersonator's conversation is accepted on the challenge `c` exactly when
`y ^ c = y ^ c₀` for its guess `c₀`. -/
theorem accepts_guessingImpersonator_iff {G : Type*} [CommGroup G] {q : ℕ} (g y : G)
    (C : Finset (ZMod q)) (ω : C × ZMod q) (c : ZMod q) :
    Accepts g y ((guessingImpersonator g C).commit y ω) c
        ((guessingImpersonator g C).respond y ω c) ↔ gpow y c = gpow y (ω.1 : ZMod q) := by
  simp only [Accepts, guessingImpersonator, simTranscript, mul_right_inj, inv_inj]

/-- A prime at least `2 ^ (n * n)`. -/
noncomputable def qP (n : ℕ) : ℕ := (Nat.exists_infinite_primes (2 ^ (n * n))).choose

theorem le_qP (n : ℕ) : 2 ^ (n * n) ≤ qP n :=
  (Nat.exists_infinite_primes (2 ^ (n * n))).choose_spec.1

instance (n : ℕ) : Fact (qP n).Prime := ⟨(Nat.exists_infinite_primes (2 ^ (n * n))).choose_spec.2⟩

instance (n : ℕ) : NeZero (qP n) := ⟨(Fact.out : (qP n).Prime).ne_zero⟩

/-- `ZMod (qP n)`, written multiplicatively: a cyclic group of prime order. -/
abbrev GP (n : ℕ) := Multiplicative (ZMod (qP n))

/-- Its generator `ofAdd 1`. -/
noncomputable abbrev gP (n : ℕ) : GP n := Multiplicative.ofAdd 1

/-- The `2 ^ (n * n)` challenges `0, 1, …, 2 ^ (n * n) - 1`. -/
noncomputable def CP (n : ℕ) : Finset (ZMod (qP n)) := (range (2 ^ (n * n))).image Nat.cast

theorem card_CP (n : ℕ) : (CP n).card = 2 ^ (n * n) := by
  rw [CP, card_image_of_injOn, card_range]
  intro a ha b hb h
  have ha' : a < qP n := lt_of_lt_of_le (mem_range.1 ha) (le_qP n)
  have hb' : b < qP n := lt_of_lt_of_le (mem_range.1 hb) (le_qP n)
  simpa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val h

instance (n : ℕ) : Nonempty (CP n) :=
  ⟨⟨0, mem_image.2 ⟨0, mem_range.2 (Nat.two_pow_pos _), Nat.cast_zero⟩⟩⟩

theorem gpow_ofAdd {p : ℕ} [NeZero p] (a c : ZMod p) :
    gpow (Multiplicative.ofAdd a) c = Multiplicative.ofAdd (c * a) := by
  rw [gpow, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Against a public key `g ^ x` with `x ≠ 0`, the guessing impersonator's conversation is
accepted only on its guess. -/
theorem eq_of_accepts (n : ℕ) {x : ZMod (qP n)} (hx : x ≠ 0) {ω : CP n × ZMod (qP n)}
    {c : ZMod (qP n)}
    (h : Accepts (gP n) (gpow (gP n) x)
      ((guessingImpersonator (gP n) (CP n)).commit (gpow (gP n) x) ω) c
      ((guessingImpersonator (gP n) (CP n)).respond (gpow (gP n) x) ω c)) :
    c = ω.1 := by
  have hy : gpow (gP n) x = Multiplicative.ofAdd x := by rw [gP, gpow_ofAdd, mul_one]
  rw [accepts_guessingImpersonator_iff, hy, gpow_ofAdd, gpow_ofAdd] at h
  exact mul_right_cancel₀ hx (Multiplicative.ofAdd.injective h)

/-- Against a public key `g ^ x` with `x ≠ 0`, the guessing impersonator succeeds only on the
guessed challenge, so with probability at most `1 / |C|`. -/
theorem winProb_impersonationAttempt_le (n : ℕ) {x : ZMod (qP n)} (hx : x ≠ 0) :
    winProb (impersonationAttempt (gP n) (CP n) (guessingImpersonator (gP n) (CP n))
      (gpow (gP n) x)) ≤ 1 / (CP n).card := by
  classical
  rw [impersonationAttempt, winProb_map_uniform, Fintype.card_prod, Fintype.card_coe]
  set W := univ.filter fun sc : (CP n × ZMod (qP n)) × CP n =>
    decide (Accepts (gP n) (gpow (gP n) x)
      ((guessingImpersonator (gP n) (CP n)).commit (gpow (gP n) x) sc.1) sc.2
      ((guessingImpersonator (gP n) (CP n)).respond (gpow (gP n) x) sc.1 sc.2)) = true
  have hW : W.card ≤ Fintype.card (CP n × ZMod (qP n)) := by
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) fun a ha b hb h => ?_
    have ha' := eq_of_accepts n hx (of_decide_eq_true (mem_filter.1 (mem_coe.1 ha)).2)
    have hb' := eq_of_accepts n hx (of_decide_eq_true (mem_filter.1 (mem_coe.1 hb)).2)
    exact Prod.ext h (Subtype.ext (by rw [ha', hb', h]))
  have hS : (0 : ℝ) < Fintype.card (CP n × ZMod (qP n)) := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < (CP n).card := by
    exact_mod_cast card_pos.mpr (nonempty_coe_sort.mp inferInstance)
  have hW' : (W.card : ℝ) ≤ Fintype.card (CP n × ZMod (qP n)) := by exact_mod_cast hW
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hS hC) hC]
  nlinarith

/-- In the direct-attack game, the guessing impersonator succeeds with probability at most
`1 / |C| + 1 / q`: on a challenge other than its guess it can succeed only for the secret key
`0`. -/
theorem winProb_impersonationGame_le (n : ℕ) :
    winProb (impersonationGame (gP n) (CP n) (guessingImpersonator (gP n) (CP n))) ≤
      1 / (CP n).card + 1 / qP n := by
  rw [impersonationGame, winProb_bind, tsum_fintype]
  have hμ : ∀ x : ZMod (qP n), ((uniformOfFintype (ZMod (qP n))) x).toReal = 1 / qP n :=
    fun x => by
      rw [uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  have hw : ∀ x : ZMod (qP n), winProb (impersonationAttempt (gP n) (CP n)
      (guessingImpersonator (gP n) (CP n)) (gpow (gP n) x)) ≤
        1 / (CP n).card + if x = 0 then 1 else 0 := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have h1 := winProb_le_one (impersonationAttempt (gP n) (CP n)
        (guessingImpersonator (gP n) (CP n)) (gpow (gP n) (0 : ZMod (qP n))))
      have h2 : (0 : ℝ) ≤ 1 / (CP n).card := by positivity
      simp only [ite_true]
      linarith
    · simpa only [hx, ite_false, add_zero] using winProb_impersonationAttempt_le n hx
  have hq : (0 : ℝ) < qP n := by exact_mod_cast (Fact.out : (qP n).Prime).pos
  calc ∑ x, ((uniformOfFintype (ZMod (qP n))) x).toReal * winProb (impersonationAttempt (gP n)
        (CP n) (guessingImpersonator (gP n) (CP n)) (gpow (gP n) x))
      ≤ ∑ x : ZMod (qP n), 1 / (qP n : ℝ) * (1 / (CP n).card + if x = 0 then 1 else 0) :=
        sum_le_sum fun x _ => by
          rw [hμ]
          exact mul_le_mul_of_nonneg_left (hw x) (by positivity)
    _ = 1 / (CP n).card + 1 / qP n := by
        rw [← mul_sum, sum_add_distrib]
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ,
          ite_true]
        field_simp

/-- `n ↦ 2 / 2 ^ (n * n)` is negligible. -/
theorem negligibleAdv_two_div : NegligibleAdv fun n => 2 / (2 : ℝ) ^ (n * n) := by
  refine NegligibleAdv.of_eventually_le fun c => ⟨c + 1, fun n hn => ?_⟩
  have hnat : 2 * n ^ c ≤ 2 ^ (n * n) := by
    calc 2 * n ^ c ≤ 2 * (2 ^ n) ^ c :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left Nat.lt_two_pow_self.le c)
      _ = 2 ^ (n * c + 1) := by rw [← pow_mul, pow_succ]; ring
      _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right two_pos (by nlinarith)
  have hn : (0 : ℝ) < (n : ℝ) ^ c := pow_pos (by exact_mod_cast (by omega : 0 < n)) c
  rw [div_le_div_iff₀ (by positivity) hn, one_mul]
  exact_mod_cast hnat

/-- In this family the guessing impersonators have negligible advantage. -/
theorem negligibleAdv_guessing : NegligibleAdv fun n =>
    winProb (impersonationGame (gP n) (CP n) (guessingImpersonator (gP n) (CP n))) :=
  negligibleAdv_two_div.mono fun n => by
    have h := winProb_impersonationGame_le n
    have hq : 1 / (qP n : ℝ) ≤ 1 / 2 ^ (n * n) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_qP n)
    rw [card_CP, Nat.cast_pow, Nat.cast_ofNat] at h
    calc _ ≤ _ := h
      _ ≤ 1 / (2 : ℝ) ^ (n * n) + 1 / 2 ^ (n * n) := by linarith
      _ = 2 / 2 ^ (n * n) := by ring

/-- So the protocol is secure against direct attacks by the class whose only family is that of
the guessing impersonators. -/
theorem secure_guessing : AsymptoticallySecure
    (fun n (A : ImpersonationAdversary (GP n) (qP n) (CP n × ZMod (qP n))) =>
      winProb (impersonationGame (gP n) (CP n) A))
    (· = fun n => guessingImpersonator (gP n) (CP n)) := by
  rintro A rfl
  exact negligibleAdv_guessing

/-- The hypotheses of the security clause of `guessing_impersonator_succeeds` hold together, for
`2 ^ (n * n)` challenges and that class, and its conclusion is that `2 ^ (-(n * n))` is
negligible. -/
example : NegligibleAdv fun n => 1 / (2 : ℝ) ^ (n * n) :=
  (guessing_impersonator_succeeds gP CP (fun n => n) card_CP).2.2
    (· = fun n => guessingImpersonator (gP n) (CP n)) rfl secure_guessing

end Cslib.Crypto.SchnorrGuessingAttackTests
