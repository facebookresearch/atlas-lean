/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.Identification.SigmaGuessingAttack

/-!
# Tests for guessing impersonation against Sigma protocols

**Schnorr satisfies the hypothesis.** For every commutative group `G`, `q ≥ 1` and `g ∈ G` with
`g ^ q = 1`, the Schnorr Sigma protocol `Schnorr.sigma q g` is special HVZK with the per-challenge
simulator `Schnorr.sigmaSimAt q g`, whose outputs `(g ^ s * (y ^ r)⁻¹, s)` are accepting for every
statement `y` and challenge `r`. So `guessing_impersonator_succeeds` applies to it.

**A small group.** In `ZMod 5` written multiplicatively, with `g = ofAdd 1` and the five
challenges of `ZMod 5`, the guessing impersonator's conversation is accepted on its guess and
rejected on another challenge for the statement `g ^ 3`. Its success probability is exactly
`1 / 5 = 1 / |C|` against `g ^ 3`, so the bound is attained; `1` against the statement `1`; and
`9 / 25 = (1 / 5) * 1 + (4 / 5) * (1 / 5)` in the direct-attack game with a uniform secret key.

**Small challenge sets.** With the five challenges of `ZMod 5` for every `n`, with the `n + 1`
challenges of `ZMod (n + 1)`, or with two parallel repetitions of the first protocol for every `n`,
the bound `1 / |C n|` (or `1 / |C n| ^ 2`) is not negligible, so no class of admissible families
that contains the guessing impersonators is secure against direct attacks.

**The security hypothesis can hold.** In `ZMod (2 ^ (n * n))` written multiplicatively, with
`g = ofAdd 1` and the key generator that always outputs the statement `g` with the witness `1`,
the guessing impersonator succeeds exactly when the challenge is its guess, with probability
`1 / 2 ^ (n * n)`, which is negligible. The class whose only family is that of the guessing
impersonators is then secure, so the hypotheses of the security clause of
`guessing_impersonator_succeeds` hold together. So do those of its clause on parallel repetitions:
against the statement `g` of `ZMod 5`, the guessing impersonator against the `k`-fold repetition
succeeds exactly when the challenges are its guesses, with probability `1 / 5 ^ k`, which is
negligible for `k = n * n`.
-/

@[expose] public section

namespace Cslib.Crypto.SigmaGuessingAttackTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.Identification
open Cslib.Crypto.Identification.SigmaProtocol
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod)

/-! ### Schnorr satisfies the hypothesis -/

/-- The Schnorr Sigma protocol is special HVZK with the simulator `sigmaSimAt`, whose outputs are
always accepting. -/
theorem schnorr_hsim {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} [NeZero q] {g : G}
    (hg : g ^ q = 1) :
    (Schnorr.sigma q g).SpecialHVZK (Schnorr.sigmaSimAt q g) ∧
      ∀ y r, ∀ tz ∈ (Schnorr.sigmaSimAt q g y r).support,
        (Schnorr.sigma q g).verify y tz.1 r tz.2 = true := by
  refine ⟨Schnorr.sigma_specialHVZK hg, fun y r tz htz => ?_⟩
  rw [Schnorr.sigmaSimAt, PMF.mem_support_map_iff] at htz
  obtain ⟨s, -, rfl⟩ := htz
  exact decide_eq_true rfl

/-! ### Computing success probabilities -/

/-- Two independent uniform draws are one uniform draw from the product. -/
theorem bind_map_uniform {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map (f a)) =
      (uniformOfFintype (α × β)).map fun p => f p.1 p.2 := by
  rw [← uniformOfFintype_prod α β, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

/-- Three independent uniform draws are one uniform draw from the product. -/
theorem bind_bind_map_uniform {α β γ δ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (F : α → β → γ → δ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).bind fun b =>
        (uniformOfFintype γ).map (F a b)) =
      (uniformOfFintype (α × β × γ)).map fun p => F p.1 p.2.1 p.2.2 := by
  rw [← uniformOfFintype_prod α (β × γ), PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp, ← uniformOfFintype_prod β γ, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp]
  rfl

/-- For a simulator that applies a function to uniform coins `r ∈ R`, an attempt of the guessing
impersonator is a uniform draw of the guess `c₀`, the coins `r` and the challenge `c`. -/
theorem impersonationAttempt_guessingImpersonator {X W K Cm Ch Z R : Type*} [Fintype Ch]
    [Nonempty Ch] [Fintype R] [Nonempty R] (P : SigmaProtocol X W K Cm Ch Z)
    (simAt : X → Ch → R → Cm × Z) (x : X) :
    P.impersonationAttempt
        (guessingImpersonator fun x e => (uniformOfFintype R).map (simAt x e)) x =
      (uniformOfFintype (Ch × R × Ch)).map fun ω =>
        P.verify x (simAt x ω.1 ω.2.1).1 ω.2.2 (simAt x ω.1 ω.2.1).2 := by
  simp only [impersonationAttempt, guessingImpersonator, PMF.bind_bind, PMF.map_comp,
    PMF.bind_map, Function.comp_def]
  exact bind_bind_map_uniform fun c₀ r c =>
    P.verify x (simAt x c₀ r).1 c (simAt x c₀ r).2

/-! ### A small group -/

/-- `ZMod 5`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- The generator `ofAdd 1`. -/
abbrev g : G5 := Multiplicative.ofAdd 1

theorem g_pow : g ^ 5 = 1 := by decide

/-- The Schnorr Sigma protocol in `G5`, with the five challenges of `ZMod 5`. -/
abbrev P5 := Schnorr.sigma 5 g

/-- Its per-challenge simulator. -/
noncomputable abbrev sim5 := Schnorr.sigmaSimAt 5 g

/-- The statement `g ^ 3`. -/
abbrev y3 : {y : G5 // y ^ 5 = 1} := ⟨gpow g (3 : ZMod 5), by decide⟩

/-- The statement `1`. -/
abbrev y1 : {y : G5 // y ^ 5 = 1} := ⟨1, one_pow _⟩

/-- With the guess `2` and the answer `4`, the guessing impersonator commits to
`g ^ 4 * (y ^ 2)⁻¹`; the verifier accepts this conversation on the challenge `2`. -/
example : P5.verify y3 (gpow g (4 : ZMod 5) * (gpow y3.1 (2 : ZMod 5))⁻¹) 2 4 = true := by
  decide

/-- It rejects it on the challenge `1`. -/
example : P5.verify y3 (gpow g (4 : ZMod 5) * (gpow y3.1 (2 : ZMod 5))⁻¹) 1 4 = false := by
  decide

theorem sim5_eq : sim5 = fun y r => (uniformOfFintype (ZMod 5)).map fun s =>
    (gpow g s * (gpow y.1 r)⁻¹, s) :=
  rfl

/-- Against the statement `g ^ 3`, the guessing impersonator succeeds with probability exactly
`1 / |C| = 1 / 5`: on 25 of the 125 triples of guess, coins and challenge. -/
theorem winProb_impersonationAttempt_y3 :
    winProb (P5.impersonationAttempt (guessingImpersonator sim5) y3) = 1 / 5 := by
  rw [sim5_eq, impersonationAttempt_guessingImpersonator, winProb_map_uniform]
  have h : (univ.filter fun ω : ZMod 5 × ZMod 5 × ZMod 5 =>
      P5.verify y3 (gpow g ω.2.1 * (gpow y3.1 ω.1)⁻¹, ω.2.1).1 ω.2.2
        (gpow g ω.2.1 * (gpow y3.1 ω.1)⁻¹, ω.2.1).2 = true).card = 25 := by
    decide +kernel
  rw [h]
  simp only [Fintype.card_prod, ZMod.card]
  norm_num

/-- The bound of `guessing_impersonator_succeeds` against `g ^ 3`, which is attained. -/
example : 1 / (5 : ℝ) ≤ winProb (P5.impersonationAttempt (guessingImpersonator sim5) y3) := by
  simpa [ZMod.card] using
    (guessing_impersonator_succeeds (fun _ => P5) (fun _ => sim5) (fun _ => PMF.pure (y3, 3))
      fun _ => schnorr_hsim g_pow).1 0 y3

/-- Against the statement `1`, it always succeeds. -/
theorem winProb_impersonationAttempt_y1 :
    winProb (P5.impersonationAttempt (guessingImpersonator sim5) y1) = 1 := by
  rw [sim5_eq, impersonationAttempt_guessingImpersonator, winProb_map_uniform]
  have h : (univ.filter fun ω : ZMod 5 × ZMod 5 × ZMod 5 =>
      P5.verify y1 (gpow g ω.2.1 * (gpow y1.1 ω.1)⁻¹, ω.2.1).1 ω.2.2
        (gpow g ω.2.1 * (gpow y1.1 ω.1)⁻¹, ω.2.1).2 = true).card = 125 := by
    decide +kernel
  rw [h]
  simp only [Fintype.card_prod, ZMod.card]
  norm_num

/-- The key generator with a uniform secret key `x` and the statement `g ^ x`. -/
noncomputable abbrev keyGen5 : PMF ({y : G5 // y ^ 5 = 1} × ZMod 5) :=
  (uniformOfFintype (ZMod 5)).map fun x => (⟨gpow g x, gpow_pow_eq_one g_pow x⟩, x)

/-- In the direct-attack game with a uniform secret key, the guessing impersonator succeeds with
probability `9 / 25`: on 225 of the 625 tuples of secret key, guess, coins and challenge. -/
theorem winProb_directAttackGame_keyGen5 :
    winProb (P5.directAttackGame keyGen5 (guessingImpersonator sim5)) = 9 / 25 := by
  rw [directAttackGame, PMF.bind_map, sim5_eq]
  simp only [Function.comp_def, impersonationAttempt_guessingImpersonator]
  rw [bind_map_uniform, winProb_map_uniform]
  have h : (univ.filter fun p : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 =>
      P5.verify ⟨gpow g p.1, gpow_pow_eq_one g_pow p.1⟩
        (gpow g p.2.2.1 * (gpow (gpow g p.1) p.2.1)⁻¹) p.2.2.2 p.2.2.1 = true).card = 225 := by
    decide +kernel
  rw [h]
  simp only [Fintype.card_prod, ZMod.card]
  norm_num

/-! ### Small challenge sets -/

/-- With the five challenges of `ZMod 5` for every `n`, no class of admissible families that
contains the guessing impersonators is secure against direct attacks. -/
example (G : ℕ → PMF ({y : G5 // y ^ 5 = 1} × ZMod 5))
    (Adm : ((n : ℕ) → {y : G5 // y ^ 5 = 1} → PMF (G5 × (ZMod 5 → ZMod 5))) → Prop)
    (hA : Adm fun _ => guessingImpersonator sim5) :
    ¬ AsymptoticallySecure
      (fun n (A : {y : G5 // y ^ 5 = 1} → PMF (G5 × (ZMod 5 → ZMod 5))) =>
        winProb (P5.directAttackGame (G n) A)) Adm := by
  intro hsec
  have h := (guessing_impersonator_succeeds (fun _ => P5) (fun _ => sim5) G
    fun _ => schnorr_hsim g_pow).2.2.1 Adm hA hsec
  simp only [ZMod.card] at h
  exact not_negligibleAdv_const (by norm_num) h

/-- Two parallel repetitions do not help either: with `1 / 5 ^ 2` in place of `1 / 5`, no class of
admissible families that contains the guessing impersonators against the repetitions is secure. -/
example (G : ℕ → PMF ({y : G5 // y ^ 5 = 1} × ZMod 5))
    (Adm : ((n : ℕ) → {y : G5 // y ^ 5 = 1} →
      PMF ((Fin 2 → G5) × ((Fin 2 → ZMod 5) → Fin 2 → ZMod 5))) → Prop)
    (hA : Adm fun _ => guessingImpersonator (parallelRepetitionSim sim5 2)) :
    ¬ AsymptoticallySecure
      (fun n (A : {y : G5 // y ^ 5 = 1} →
          PMF ((Fin 2 → G5) × ((Fin 2 → ZMod 5) → Fin 2 → ZMod 5))) =>
        winProb ((P5.parallelRepetition 2).directAttackGame (G n) A)) Adm := by
  intro hsec
  have h := ((guessing_impersonator_succeeds (fun _ => P5) (fun _ => sim5) G
    fun _ => schnorr_hsim g_pow).2.2.2 fun _ => 2).2 Adm hA hsec
  simp only [ZMod.card] at h
  exact not_negligibleAdv_const (by norm_num) h

/-- `ZMod (n + 1)`, written multiplicatively. -/
abbrev GS (n : ℕ) := Multiplicative (ZMod (n + 1))

/-- Its element `ofAdd 1`. -/
abbrev gS (n : ℕ) : GS n := Multiplicative.ofAdd 1

theorem gS_pow (n : ℕ) : gS n ^ (n + 1) = 1 := by
  rw [gS, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- `n ↦ 1 / (n + 1)` is not negligible: it is not eventually below `1 / n ^ 2`. -/
theorem not_negligibleAdv_inv_succ : ¬ NegligibleAdv fun n => 1 / ((n : ℝ) + 1) := by
  intro h
  obtain ⟨N, hN⟩ := h.eventually_le 2
  have h1 := hN (N + 2) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  push_cast at h1
  nlinarith

/-- With the `n + 1` challenges of `ZMod (n + 1)`, polynomially many, no class of admissible
families that contains the guessing impersonators is secure against direct attacks. -/
example (G : (n : ℕ) → PMF ({y : GS n // y ^ (n + 1) = 1} × ZMod (n + 1)))
    (Adm : ((n : ℕ) → {y : GS n // y ^ (n + 1) = 1} →
      PMF (GS n × (ZMod (n + 1) → ZMod (n + 1)))) → Prop)
    (hA : Adm fun n => guessingImpersonator (Schnorr.sigmaSimAt (n + 1) (gS n))) :
    ¬ AsymptoticallySecure
      (fun n (A : {y : GS n // y ^ (n + 1) = 1} → PMF (GS n × (ZMod (n + 1) → ZMod (n + 1)))) =>
        winProb ((Schnorr.sigma (n + 1) (gS n)).directAttackGame (G n) A)) Adm := by
  intro hsec
  have h := (guessing_impersonator_succeeds (fun n => Schnorr.sigma (n + 1) (gS n))
    (fun n => Schnorr.sigmaSimAt (n + 1) (gS n)) G fun n => schnorr_hsim (gS_pow n)).2.2.1
    Adm hA hsec
  simp only [ZMod.card, Nat.cast_add, Nat.cast_one] at h
  exact not_negligibleAdv_inv_succ h

/-! ### A family in which the security hypothesis holds -/

/-- The modulus `2 ^ (n * n)`. -/
abbrev m (n : ℕ) : ℕ := 2 ^ (n * n)

instance (n : ℕ) : NeZero (m n) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- `ZMod (2 ^ (n * n))`, written multiplicatively. -/
abbrev GT (n : ℕ) := Multiplicative (ZMod (m n))

/-- Its element `ofAdd 1`. -/
abbrev gT (n : ℕ) : GT n := Multiplicative.ofAdd 1

theorem gT_pow (n : ℕ) : gT n ^ m n = 1 := by
  rw [gT, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

theorem gpow_gT (n : ℕ) (c : ZMod (m n)) : gpow (gT n) c = Multiplicative.ofAdd c := by
  rw [gpow, gT, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]

/-- The statement `g`, with the witness `1`. -/
abbrev yT (n : ℕ) : {y : GT n // y ^ m n = 1} := ⟨gT n, gT_pow n⟩

/-- The key generator that always outputs the statement `g` with the witness `1`. -/
noncomputable abbrev keyGenT (n : ℕ) : PMF ({y : GT n // y ^ m n = 1} × ZMod (m n)) :=
  PMF.pure (yT n, 1)

example (n : ℕ) : (Schnorr.sigma (m n) (gT n)).Rel (yT n) 1 := by
  show gpow (gT n) 1 = gT n
  rw [gpow_gT]

/-- Against the statement `g`, the guessing impersonator's conversation is accepted exactly when
the challenge is its guess. -/
theorem verify_yT_iff (n : ℕ) (ω : ZMod (m n) × ZMod (m n) × ZMod (m n)) :
    (Schnorr.sigma (m n) (gT n)).verify (yT n)
        (gpow (gT n) ω.2.1 * (gpow (yT n).1 ω.1)⁻¹) ω.2.2 ω.2.1 = true ↔ ω.2.2 = ω.1 := by
  rw [Schnorr.sigma_verify_eq_true_iff, Schnorr.Accepts, mul_right_inj, inv_inj]
  show gpow (gT n) ω.2.2 = gpow (gT n) ω.1 ↔ _
  rw [gpow_gT, gpow_gT]
  exact Multiplicative.ofAdd.injective.eq_iff

/-- So the guessing impersonator succeeds with probability exactly `1 / 2 ^ (n * n)`. -/
theorem winProb_directAttackGame_keyGenT (n : ℕ) :
    winProb ((Schnorr.sigma (m n) (gT n)).directAttackGame (keyGenT n)
      (guessingImpersonator (Schnorr.sigmaSimAt (m n) (gT n)))) = 1 / (2 : ℝ) ^ (n * n) := by
  classical
  rw [directAttackGame, PMF.pure_bind]
  change winProb ((Schnorr.sigma (m n) (gT n)).impersonationAttempt (guessingImpersonator
    fun y r => (uniformOfFintype (ZMod (m n))).map fun s => (gpow (gT n) s * (gpow y.1 r)⁻¹, s))
    (yT n)) = _
  rw [impersonationAttempt_guessingImpersonator, winProb_map_uniform]
  have hfilter : (univ.filter fun ω : ZMod (m n) × ZMod (m n) × ZMod (m n) =>
      (Schnorr.sigma (m n) (gT n)).verify (yT n)
        (gpow (gT n) ω.2.1 * (gpow (yT n).1 ω.1)⁻¹, ω.2.1).1 ω.2.2
        (gpow (gT n) ω.2.1 * (gpow (yT n).1 ω.1)⁻¹, ω.2.1).2 = true) =
      univ.image fun p : ZMod (m n) × ZMod (m n) => (p.1, p.2, p.1) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (verify_yT_iff n (a, b, c)).trans ⟨fun h => ⟨(a, b), ?_⟩, fun ⟨p, h⟩ => ?_⟩
    · dsimp only at h ⊢
      rw [h]
    · simp only [Prod.mk.injEq] at h
      exact h.2.2.symm.trans h.1
  rw [hfilter, card_image_of_injective _ fun p p' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1]
  simp only [card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (0 : ℝ) < 2 ^ (n * n) := by positivity
  field_simp

/-- `n ↦ 1 / 2 ^ (n * n)` is negligible. -/
theorem negligibleAdv_inv_two_pow : NegligibleAdv fun n => 1 / (2 : ℝ) ^ (n * n) := by
  refine NegligibleAdv.of_eventually_le fun c => ⟨c + 1, fun n hn => ?_⟩
  have hnat : n ^ c ≤ 2 ^ (n * n) :=
    calc n ^ c ≤ (2 ^ n) ^ c := Nat.pow_le_pow_left Nat.lt_two_pow_self.le c
      _ = 2 ^ (n * c) := by rw [← pow_mul]
      _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left n (by omega))
  have hn : (0 : ℝ) < (n : ℝ) ^ c := pow_pos (by exact_mod_cast (by omega : 0 < n)) c
  rw [div_le_div_iff₀ (by positivity) hn, one_mul, one_mul]
  exact_mod_cast hnat

/-- So the protocols are secure against direct attacks by the class whose only family is that of
the guessing impersonators, and the hypotheses of the security clause of
`guessing_impersonator_succeeds` hold together; its conclusion is that `1 / 2 ^ (n * n)` is
negligible. -/
example : NegligibleAdv fun n => 1 / (Fintype.card (ZMod (m n)) : ℝ) := by
  have hsec : AsymptoticallySecure
      (fun n (A : {y : GT n // y ^ m n = 1} → PMF (GT n × (ZMod (m n) → ZMod (m n)))) =>
        winProb ((Schnorr.sigma (m n) (gT n)).directAttackGame (keyGenT n) A))
      (· = fun n => guessingImpersonator (Schnorr.sigmaSimAt (m n) (gT n))) := by
    rintro A rfl
    simpa only [winProb_directAttackGame_keyGenT] using negligibleAdv_inv_two_pow
  exact (guessing_impersonator_succeeds (fun n => Schnorr.sigma (m n) (gT n))
    (fun n => Schnorr.sigmaSimAt (m n) (gT n)) keyGenT fun n => schnorr_hsim (gT_pow n)).2.2.1
    (· = fun n => guessingImpersonator (Schnorr.sigmaSimAt (m n) (gT n))) rfl hsec

/-! ### A family of repetitions in which the security hypothesis holds -/

/-- A game that succeeds with probability `r` for every value drawn succeeds with probability
`r`. -/
theorem winProb_bind_eq {α : Type*} (μ : PMF α) (F : α → PMF Bool) {r : ℝ}
    (h : ∀ a ∈ μ.support, winProb (F a) = r) : winProb (μ.bind F) = r := by
  rw [winProb_bind]
  have hterm : ∀ a, (μ a).toReal * winProb (F a) = (μ a).toReal * r := fun a => by
    by_cases ha : a ∈ μ.support
    · rw [h a ha]
    · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  simp_rw [hterm]
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq fun a => μ.apply_ne_top a, μ.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-- The statement `g`, with the witness `1`. -/
abbrev yg : {y : G5 // y ^ 5 = 1} := ⟨g, g_pow⟩

theorem gpow_g (c : ZMod 5) : gpow g c = Multiplicative.ofAdd c := by
  rw [gpow, g, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]

/-- Against the statement `g`, the guessing impersonator against the `k`-fold repetition succeeds
exactly when the challenges are its guesses, with probability `1 / 5 ^ k`. -/
theorem winProb_directAttackGame_parallelRepetition (k : ℕ) :
    winProb ((P5.parallelRepetition k).directAttackGame (PMF.pure (yg, 1))
      (guessingImpersonator (parallelRepetitionSim sim5 k))) = 1 / 5 ^ k := by
  classical
  rw [directAttackGame, PMF.pure_bind, impersonationAttempt, guessingImpersonator, PMF.bind_bind]
  refine winProb_bind_eq _ _ fun e₀ _ => ?_
  rw [PMF.bind_map]
  refine winProb_bind_eq _ _ fun tz htz => ?_
  rw [Function.comp_apply, winProb_map_uniform]
  rw [parallelRepetitionSim, PMF.mem_support_map_iff] at htz
  obtain ⟨f, hf, rfl⟩ := htz
  rw [Bitwise.mem_support_piPMF] at hf
  have hfilter : (univ.filter fun c : Fin k → ZMod 5 =>
      (P5.parallelRepetition k).verify yg (fun i => (f i).1) c (fun i => (f i).2) = true) =
      {e₀} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton, parallelRepetition,
      decide_eq_true_eq]
    constructor
    · intro hc
      funext i
      have hfi := hf i
      rw [sim5_eq, PMF.mem_support_map_iff] at hfi
      obtain ⟨s, -, hs⟩ := hfi
      have := hc i
      rw [← hs, Schnorr.sigma_verify_eq_true_iff, Schnorr.Accepts, mul_right_inj, inv_inj,
        gpow_g, gpow_g] at this
      exact Multiplicative.ofAdd.injective this
    · rintro rfl i
      have hfi := hf i
      rw [sim5_eq, PMF.mem_support_map_iff] at hfi
      obtain ⟨s, -, hs⟩ := hfi
      rw [← hs]
      exact decide_eq_true rfl
  rw [hfilter, card_singleton, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  ring

/-- With `n * n` repetitions against the statement `g`, the guessing impersonators have
negligible advantage, so the class whose only family is theirs is secure, and the hypotheses of
the repetition clause of `guessing_impersonator_succeeds` hold together; its conclusion is that
`1 / 5 ^ (n * n)` is negligible. -/
example : NegligibleAdv fun n => 1 / (Fintype.card (ZMod 5) : ℝ) ^ (n * n) := by
  have hsec : AsymptoticallySecure
      (fun n (A : {y : G5 // y ^ 5 = 1} →
          PMF ((Fin (n * n) → G5) × ((Fin (n * n) → ZMod 5) → Fin (n * n) → ZMod 5))) =>
        winProb ((P5.parallelRepetition (n * n)).directAttackGame (PMF.pure (yg, 1)) A))
      (· = fun n => guessingImpersonator (parallelRepetitionSim sim5 (n * n))) := by
    rintro A rfl
    refine negligibleAdv_inv_two_pow.mono fun n => ?_
    dsimp only
    rw [winProb_directAttackGame_parallelRepetition]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  exact ((guessing_impersonator_succeeds (fun _ => P5) (fun _ => sim5) (fun _ => PMF.pure (yg, 1))
    fun _ => schnorr_hsim g_pow).2.2.2 fun n => n * n).2
    (· = fun n => guessingImpersonator (parallelRepetitionSim sim5 (n * n))) rfl hsec

end Cslib.Crypto.SigmaGuessingAttackTests
