/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.Framework.Rewinding
public import CSLibExt.Crypto.Identification.Sigma
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# Schnorr identification against direct and eavesdropping attacks

Let `G` be a commutative group, `q` a prime and `g ∈ G` with `g ^ q = 1` (for instance a
generator of a cyclic group of order `q`, the setting of Boneh and Shoup), with exponents in
`ZMod q` (`gpow g x = g ^ x.val`), and let `C ⊆ ZMod q` be a nonempty set of `N = |C|` challenges.
In Schnorr's identification protocol with secret key `x` and public key `y = g ^ x`, the verifier
of `sigma q g` accepts a conversation `(I, c, z)` when `g ^ z * (y ^ c)⁻¹ = I`; here the challenge
`c` is uniform in `C`. Adversaries are deterministic functions of uniform coins in a finite
nonempty type `S`, as in the rest of the framework.

* `Impersonator G q S`: from the public key `y` and coins `s` it commits to `commit y s`, and it
  answers a challenge `c` with `respond y s c`. Its state after committing is a function of `y`
  and `s`, so answering a second challenge from the same key and coins rewinds it.
* `directAttackGame hg C A` (Boneh and Shoup, Attack Game 18.1): `x`, `s` and `c ∈ C` are uniform
  and independent, and `A` wins when the verifier accepts `(commit y s, c, respond y s c)`.
* `rewindSolver C A`: on `h` with coins `(s, c, c')` it outputs `(z - z') / (c - c')`, where `z`
  and `z'` are the answers of `A` to `c` and `c'` from the same key and coins. It runs `A` twice,
  so it takes about twice the time of `A`; the framework has no cost model, so the construction
  is explicit and no running time is stated.
* `sq_sub_div_card_le_dlogAdvantage_rewindSolver` (Theorem 19.1, inequality (19.1)): for `ε` the
  advantage of `A` and `ε'` that of `rewindSolver C A` in `dlogGame`, `ε ^ 2 - ε / N ≤ ε'`. The
  rewinding lemma `sq_sub_div_card_le_winProb_rewind` gives two accepting conversations with the
  same commitment and distinct challenges with that probability, and special soundness
  `extract_spec` turns them into a discrete logarithm. `winProb_directAttackGame_le`
  (inequality (19.2)): `ε ≤ 1 / N + √ε'`.
* `map_honestTranscript_eq_map_simTranscript` (honest-verifier zero knowledge, Theorem 19.4): the
  honest conversation `(g ^ k, c, c x + k)`, for `(k, c)` uniform on `ZMod q × C`, has the law of
  the simulated conversation `(g ^ s * (y ^ c)⁻¹, c, s)`, for `(c, s)` uniform on `C × ZMod q`.
* `Eavesdropper G q Q S` and `eavesdropGame hg C A` (Attack Game 18.2): both moves of the
  adversary also take `Q` honest conversations, whose prover coins and challenges are uniform and
  independent of each other and of the rest. `Eavesdropper.toImpersonator g C A` runs `A` on
  conversations it simulates from its own coins, and `eavesdropGame_eq_directAttackGame`
  (Theorems 19.3 and 19.5) says that it wins the direct-attack game exactly as often as `A` wins
  the eavesdropping game.
* `directAttack_asymptoticallySecure` and `eavesdrop_asymptoticallySecure`: for families of
  groups, primes, elements `g n` with `g n ^ q n = 1` and challenge sets indexed by the security
  parameter `n`, if every admissible family of discrete-logarithm algorithms has negligible
  advantage (the discrete-logarithm assumption) and `n ↦ 1 / N n` is negligible (`N`
  superpolynomial), then every admissible family of impersonation adversaries has negligible
  advantage in the direct-attack game, and every admissible family of eavesdropping adversaries
  in the eavesdropping game. The classes of admissible families are parameters, as in
  `Framework.AsymptoticallySecure`, and the theorems assume that the reductions map admissible
  families to admissible families. There is no polynomial-time model, and this assumption stands
  for the running-time statements of the source: the rewinding algorithm runs the adversary
  twice, and the simulating impersonator runs the simulator `Q n` times.
* `secure_against_direct_attacks` states all of these together.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017,
  Sections 18.3 and 18.5 (Attack Games 18.1 and 18.2), Theorem 19.1 and Section 19.1.1
  (Theorems 19.3 to 19.5).
-/

@[expose] public section

namespace Cslib.Crypto.Identification.Schnorr

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_prod)

/-! ### Probability lemmas -/

-- A test that holds whenever another one does succeeds at least as often.
private theorem winProb_map_le_of_imp {α : Type*} (μ : PMF α) {f f' : α → Bool}
    (h : ∀ a, f a = true → f' a = true) : winProb (μ.map f) ≤ winProb (μ.map f') := by
  rw [winProb, winProb]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun a => ?_
  cases hfa : f a
  · simp
  · simp [h a hfa]

-- Three independent uniform draws are one uniform draw from the product.
private theorem bind_bind_map_uniform {α β γ δ : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [Fintype γ] [Nonempty γ] (F : α → β → γ → δ) :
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

-- The square root of a negligible function is negligible.
private theorem negligibleAdv_sqrt {ε : ℕ → ℝ} (h : NegligibleAdv ε) :
    NegligibleAdv fun n => √(ε n) := by
  refine NegligibleAdv.of_eventually_le fun c => ?_
  obtain ⟨N, hN⟩ := h.eventually_le (2 * c)
  refine ⟨N, fun n hn => ?_⟩
  calc √(ε n) ≤ √(1 / (n : ℝ) ^ (2 * c)) := Real.sqrt_le_sqrt (hN n hn)
    _ = √((1 / (n : ℝ) ^ c) ^ 2) := by rw [div_pow, one_pow, ← pow_mul, mul_comm]
    _ = 1 / (n : ℝ) ^ c := Real.sqrt_sq (by positivity)

/-! ### Adversaries and games -/

-- An impersonation adversary with coins in `S` (Boneh and Shoup, Attack Game 18.1): on the public
-- key `y` and its coins `s` it commits to `commit y s`, and it answers a challenge `c` with
-- `respond y s c`. Its state after the commitment is a function of `y` and `s`, so answering a
-- second challenge with the same key and coins rewinds it to that point.
structure Impersonator (G : Type*) (q : ℕ) (S : Type*) where
  commit : G → S → G
  respond : G → S → ZMod q → ZMod q

-- An eavesdropping impersonation adversary with coins in `S` (Boneh and Shoup, Attack Game 18.2):
-- an impersonator whose two moves also take the `Q` conversations `(I, c, z)` it has seen.
structure Eavesdropper (G : Type*) (q Q : ℕ) (S : Type*) where
  commit : G → (Fin Q → G × ZMod q × ZMod q) → S → G
  respond : G → (Fin Q → G × ZMod q × ZMod q) → S → ZMod q → ZMod q

section Concrete

variable {G : Type*} [CommGroup G] {q : ℕ} {S : Type*} {Q : ℕ}

-- The public key `g ^ x` of the secret key `x`, as a statement of the Sigma protocol `sigma q g`.
def publicKey {g : G} (hg : g ^ q = 1) (x : ZMod q) : {y : G // y ^ q = 1} :=
  ⟨gpow g x, gpow_pow_eq_one hg x⟩

-- The discrete-logarithm algorithm built from `A` by rewinding (Boneh and Shoup, proof of
-- Theorem 19.1): on `h` with coins `(s, c, c')` it gets the answers `z` and `z'` of `A` to the
-- challenges `c` and `c'`, from the same key and coins, and outputs `(z - z') / (c - c')`.
def rewindSolver (C : Finset (ZMod q)) (A : Impersonator G q S) : G → S × C × C → ZMod q :=
  fun h ω => extract ω.2.1 (A.respond h ω.1 ω.2.1) ω.2.2 (A.respond h ω.1 ω.2.2)

section Transcripts

variable [NeZero q]

-- The honest conversations `(g ^ k, c, c x + k)` for the secret key `x`, with prover coins
-- `k = (t i).1` and challenges `c = (t i).2`.
def honestTranscripts (g : G) (C : Finset (ZMod q)) (x : ZMod q) (t : Fin Q → ZMod q × C) :
    Fin Q → G × ZMod q × ZMod q :=
  fun i => honestTranscript g x ((t i).1, (t i).2)

-- The simulated conversations `(g ^ s * (y ^ c)⁻¹, c, s)` for the public key `y`, with challenges
-- `c = (u i).1` and answers `s = (u i).2`.
def simTranscripts (g : G) (C : Finset (ZMod q)) (y : G) (u : Fin Q → C × ZMod q) :
    Fin Q → G × ZMod q × ZMod q :=
  fun i => simTranscript g y ((u i).1, (u i).2)

-- The impersonator that runs the eavesdropper `A` on conversations it simulates from its own
-- coins (Boneh and Shoup, proof of Theorem 19.3).
def Eavesdropper.toImpersonator (g : G) (C : Finset (ZMod q)) (A : Eavesdropper G q Q S) :
    Impersonator G q (S × (Fin Q → C × ZMod q)) where
  commit y ω := A.commit y (simTranscripts g C y ω.2) ω.1
  respond y ω c := A.respond y (simTranscripts g C y ω.2) ω.1 c

/-! ### Honest-verifier zero knowledge -/

-- The simulated conversation with challenge `r` and answer `r x + k` is the honest one with prover
-- coins `k` and challenge `r`.
theorem simTranscript_respond {g : G} (hg : g ^ q = 1) (x k r : ZMod q) :
    simTranscript g (gpow g x) (r, respond x k r) = honestTranscript g x (k, r) := by
  simp only [simTranscript, honestTranscript]
  congr 1
  rw [respond, gpow_add hg, mul_comm r x, gpow_mul hg, mul_comm, ← mul_assoc, inv_mul_cancel,
    one_mul]

-- Honest-verifier zero knowledge with challenges uniform in `C` (Boneh and Shoup, Theorem 19.4):
-- the honest conversation `(g ^ k, c, c x + k)`, for `(k, c)` uniform on `ZMod q × C`, has the law
-- of the simulated conversation `(g ^ s * (y ^ c)⁻¹, c, s)`, for `(c, s)` uniform on `C × ZMod q`.
theorem map_honestTranscript_eq_map_simTranscript {g : G} (hg : g ^ q = 1)
    (C : Finset (ZMod q)) [Nonempty C] (x : ZMod q) :
    (uniformOfFintype (ZMod q × C)).map (fun kc => honestTranscript g x (kc.1, kc.2)) =
      (uniformOfFintype (C × ZMod q)).map fun cs => simTranscript g (gpow g x) (cs.1, cs.2) := by
  let e : ZMod q × C ≃ C × ZMod q :=
    { toFun := fun kc => (kc.2, respond x kc.1 kc.2)
      invFun := fun cs => (cs.2 - cs.1 * x, cs.1)
      left_inv := fun kc => by simp [respond]
      right_inv := fun cs => by simp [respond] }
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext kc
  exact (simTranscript_respond hg x kc.1 kc.2).symm

end Transcripts

variable [DecidableEq G]

-- Whether the verifier of `sigma q g` accepts the impersonator `A` on the secret key `ω.1`, the
-- coins `ω.2` and the challenge `c`.
def directAttackWins {g : G} (hg : g ^ q = 1) (A : Impersonator G q S) (ω : ZMod q × S)
    (c : ZMod q) : Bool :=
  (sigma q g).verify (publicKey hg ω.1) (A.commit (gpow g ω.1) ω.2) c
    (A.respond (gpow g ω.1) ω.2 c)

variable [NeZero q]

-- Whether the verifier of `sigma q g` accepts the eavesdropper `A` on the secret key `ω.1`, the
-- coins `ω.2.1`, the honest conversations made from `ω.2.2` and the challenge `c`.
def eavesdropWins {g : G} (hg : g ^ q = 1) (C : Finset (ZMod q)) (A : Eavesdropper G q Q S)
    (ω : ZMod q × S × (Fin Q → ZMod q × C)) (c : ZMod q) : Bool :=
  (sigma q g).verify (publicKey hg ω.1)
    (A.commit (gpow g ω.1) (honestTranscripts g C ω.1 ω.2.2) ω.2.1) c
    (A.respond (gpow g ω.1) (honestTranscripts g C ω.1 ω.2.2) ω.2.1 c)

variable [Fintype S] [Nonempty S]

-- The direct-attack game (Boneh and Shoup, Attack Game 18.1) with challenges uniform in `C`: the
-- secret key `x`, the coins `s` and the challenge `c ∈ C` are uniform and independent, and `A`
-- wins when the verifier of `sigma q g` accepts `(A.commit y s, c, A.respond y s c)` for the
-- public key `y = g ^ x`.
noncomputable def directAttackGame {g : G} (hg : g ^ q = 1) (C : Finset (ZMod q)) [Nonempty C]
    (A : Impersonator G q S) : PMF Bool :=
  (uniformOfFintype (ZMod q × S)).bind fun ω =>
    (uniformOfFintype C).map fun c : C => directAttackWins hg A ω c

-- The eavesdropping game (Boneh and Shoup, Attack Game 18.2) with challenges uniform in `C`: as
-- the direct-attack game, and `A` also sees `Q` honest conversations whose prover coins and
-- challenges are uniform, independent of each other and of the rest.
noncomputable def eavesdropGame {g : G} (hg : g ^ q = 1) (C : Finset (ZMod q)) [Nonempty C]
    (A : Eavesdropper G q Q S) : PMF Bool :=
  (uniformOfFintype (ZMod q × S × (Fin Q → ZMod q × C))).bind fun ω =>
    (uniformOfFintype C).map fun c : C => eavesdropWins hg C A ω c

/-! ### Direct attacks: rewinding and special soundness -/

-- Inequality (19.1) of Boneh and Shoup, Theorem 19.1: `ε ^ 2 - ε / N ≤ ε'`.
theorem sq_sub_div_card_le_dlogAdvantage_rewindSolver [Fact q.Prime] {g : G} (hg : g ^ q = 1)
    (C : Finset (ZMod q)) [Nonempty C] (A : Impersonator G q S) :
    winProb (directAttackGame hg C A) ^ 2 - winProb (directAttackGame hg C A) / C.card ≤
      dlogAdvantage q g (rewindSolver C A) := by
  classical
  have hrw := sq_sub_div_card_le_winProb_rewind (uniformOfFintype (ZMod q × S))
    fun ω (c : C) => directAttackWins hg A ω c
  rw [Fintype.card_coe] at hrw
  unfold directAttackGame
  refine hrw.trans ?_
  let e : (ZMod q × S) × C × C ≃ ZMod q × S × C × C :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun ω => ((ω.1, ω.2.1), ω.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [bind_bind_map_uniform, dlogAdvantage, dlogGame, ← uniformOfFintype_map_equiv e,
    PMF.map_comp]
  refine winProb_map_le_of_imp _ fun p hp => ?_
  obtain ⟨⟨x, s⟩, c, c'⟩ := p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨h₁, h₂⟩, hne⟩ := hp
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, rewindSolver]
  exact decide_eq_true (extract_spec hg (gpow_pow_eq_one hg x) (fun h => hne (Subtype.ext h))
    (sigma_verify_eq_true_iff.1 h₁) (sigma_verify_eq_true_iff.1 h₂))

-- Inequality (19.2) of Boneh and Shoup, Theorem 19.1: `ε ≤ 1 / N + √ε'`.
theorem winProb_directAttackGame_le [Fact q.Prime] {g : G} (hg : g ^ q = 1)
    (C : Finset (ZMod q)) [Nonempty C] (A : Impersonator G q S) :
    winProb (directAttackGame hg C A) ≤
      1 / C.card + √(dlogAdvantage q g (rewindSolver C A)) := by
  have h := sq_sub_div_card_le_dlogAdvantage_rewindSolver hg C A
  set ε := winProb (directAttackGame hg C A)
  set ε' := dlogAdvantage q g (rewindSolver C A)
  have hN : (0 : ℝ) < C.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹Nonempty C›)
  rcases le_or_gt ε (1 / C.card) with hε | hε
  · exact hε.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have hsq : (ε - 1 / C.card) ^ 2 ≤ ε' := by
      have hpos : 0 ≤ (ε - 1 / C.card) / C.card := div_nonneg (by linarith) hN.le
      have : (ε - 1 / C.card) ^ 2 = ε ^ 2 - ε / C.card - (ε - 1 / C.card) / C.card := by
        field_simp
      linarith
    linarith [le_abs_self (ε - 1 / C.card), Real.abs_le_sqrt hsq]

/-! ### Eavesdropping attacks -/

-- Boneh and Shoup, Theorems 19.3 and 19.5: the impersonator that simulates the conversations wins
-- the direct-attack game exactly as often as the eavesdropper wins the eavesdropping game.
theorem eavesdropGame_eq_directAttackGame {g : G} (hg : g ^ q = 1) (C : Finset (ZMod q))
    [Nonempty C] (A : Eavesdropper G q Q S) :
    eavesdropGame hg C A = directAttackGame hg C (A.toImpersonator g C) := by
  let e : ZMod q × S × (Fin Q → ZMod q × C) ≃ ZMod q × S × (Fin Q → C × ZMod q) :=
    { toFun := fun ω => (ω.1, ω.2.1, fun i => ((ω.2.2 i).2, respond ω.1 (ω.2.2 i).1 (ω.2.2 i).2))
      invFun := fun ω => (ω.1, ω.2.1, fun i => ((ω.2.2 i).2 - (ω.2.2 i).1 * ω.1, (ω.2.2 i).1))
      left_inv := fun ω => by simp [respond]
      right_inv := fun ω => by simp [respond] }
  have hw : ∀ ω c, eavesdropWins hg C A ω c =
      directAttackWins hg (A.toImpersonator g C) (e ω) c := by
    intro ω c
    have hT : simTranscripts g C (gpow g ω.1)
        (fun i => ((ω.2.2 i).2, respond ω.1 (ω.2.2 i).1 (ω.2.2 i).2)) =
          honestTranscripts g C ω.1 ω.2.2 :=
      funext fun i => simTranscript_respond hg ω.1 _ _
    simp only [eavesdropWins, directAttackWins, Eavesdropper.toImpersonator, e, Equiv.coe_fn_mk,
      hT]
  rw [eavesdropGame, directAttackGame, ← uniformOfFintype_map_equiv e, PMF.bind_map]
  congr 1
  funext ω
  simp only [Function.comp_apply, hw]

end Concrete

/-! ### Asymptotic security -/

section Asymptotic

variable {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] {q : ℕ → ℕ}
  [∀ n, Fact (q n).Prime] {g : (n : ℕ) → G n} (hg : ∀ n, g n ^ q n = 1)
  (C : (n : ℕ) → Finset (ZMod (q n))) [∀ n, Nonempty (C n)] {S : ℕ → Type*}
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]

-- Theorem 19.1 of Boneh and Shoup, asymptotically: under the discrete-logarithm assumption, with
-- `N` superpolynomial, every admissible family of impersonators has negligible advantage, when the
-- rewinding algorithm of an admissible family is admissible.
theorem directAttack_asymptoticallySecure
    (AdmA : ((n : ℕ) → Impersonator (G n) (q n) (S n)) → Prop)
    (AdmB : ((n : ℕ) → G n → S n × C n × C n → ZMod (q n)) → Prop)
    (hred : ∀ A, AdmA A → AdmB fun n => rewindSolver (C n) (A n))
    (hDL : AsymptoticallySecure
      (fun n (B : G n → S n × C n × C n → ZMod (q n)) => dlogAdvantage (q n) (g n) B) AdmB)
    (hN : NegligibleAdv fun n => 1 / ((C n).card : ℝ)) :
    AsymptoticallySecure
      (fun n (A : Impersonator (G n) (q n) (S n)) => winProb (directAttackGame (hg n) (C n) A))
      AdmA :=
  fun A hA => (hN.add (negligibleAdv_sqrt (hDL _ (hred A hA)))).mono fun n =>
    winProb_directAttackGame_le (hg n) (C n) (A n)

-- Theorem 19.5 of Boneh and Shoup, asymptotically, under the assumptions of Theorem 19.1: every
-- admissible family of eavesdroppers with `Q n` conversations has negligible advantage, when the
-- rewinding algorithm of the simulating impersonator of an admissible family is admissible.
theorem eavesdrop_asymptoticallySecure (Q : ℕ → ℕ)
    (AdmE : ((n : ℕ) → Eavesdropper (G n) (q n) (Q n) (S n)) → Prop)
    (AdmB : ((n : ℕ) → G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n →
      ZMod (q n)) → Prop)
    (hred : ∀ A, AdmE A → AdmB fun n => rewindSolver (C n) ((A n).toImpersonator (g n) (C n)))
    (hDL : AsymptoticallySecure
      (fun n (B : G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n → ZMod (q n)) =>
        dlogAdvantage (q n) (g n) B) AdmB)
    (hN : NegligibleAdv fun n => 1 / ((C n).card : ℝ)) :
    AsymptoticallySecure
      (fun n (A : Eavesdropper (G n) (q n) (Q n) (S n)) =>
        winProb (eavesdropGame (hg n) (C n) A)) AdmE :=
  fun A hA => (hN.add (negligibleAdv_sqrt (hDL _ (hred A hA)))).mono fun n =>
    (congrArg winProb (eavesdropGame_eq_directAttackGame (hg n) (C n) (A n))).trans_le
      (winProb_directAttackGame_le (hg n) (C n) _)

variable (S) in
/-- **Schnorr identification is secure against direct attacks.** For each $n \in \mathbb{N}$ let
$G_n$ be a commutative group, $q_n$ a prime, $g_n \in G_n$ with $g_n^{q_n} = 1$ (for instance a
generator of a cyclic group $G_n$ of order $q_n$), $C_n \subseteq \mathbb{Z}/q_n$ a nonempty set of
$N_n = |C_n|$ challenges, $S_n$ a finite nonempty set of coins and $Q_n \in \mathbb{N}$; for
$h \in G_n$ and $a \in \mathbb{Z}/q_n$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the
representative of $a$ in $\{0, \dots, q_n - 1\}$, and for $u \in \mathbb{Z}/q_n$ write $u^{-1}$ for
its inverse in $\mathbb{Z}/q_n$, with $0^{-1} = 0$. In Schnorr's identification protocol, as a Sigma
protocol, the secret key is $x \in \mathbb{Z}/q_n$, the public key is $y = g_n^x$, and the verifier
accepts a conversation $(I, c, z)$ when $g_n^z (y^c)^{-1} = I$. An impersonation adversary $A$ maps
$y \in G_n$ and coins $s \in S_n$ to a commitment $A_1(y, s) \in G_n$, and a challenge $c$ to an
answer $A_2(y, s, c) \in \mathbb{Z}/q_n$. In the direct-attack game $x$, $s$ and $c \in C_n$ are
uniform and independent, and the advantage $\varepsilon$ of $A$ is the probability that the verifier
accepts $(A_1(y, s), c, A_2(y, s, c))$. The discrete-logarithm algorithm $B$ made from $A$ maps
$h \in G_n$ and coins $(s, c, c') \in S_n \times C_n \times C_n$ to
$(A_2(h, s, c) - A_2(h, s, c'))(c - c')^{-1}$, running $A$ twice from the same key and coins; its
advantage $\varepsilon'$ in the discrete-logarithm experiment is the probability that
$g_n^{B(g_n^x, \omega)} = g_n^x$ for $x \in \mathbb{Z}/q_n$ and coins $\omega$ uniform and
independent. A function of $n$ is negligible when for every $k$ it is at most $1/n^k$ for all large
$n$. Then:

1. for all $n$ and $A$, $\varepsilon' \ge \varepsilon^2 - \varepsilon / N_n$ and
   $\varepsilon \le 1/N_n + \sqrt{\varepsilon'}$;
2. take any class of admissible families $(A_n)_n$ of impersonation adversaries and any class of
   admissible families of discrete-logarithm algorithms with coins in $S_n \times C_n \times C_n$,
   such that the algorithms $B$ made from an admissible family form an admissible family. If every
   admissible family of discrete-logarithm algorithms has negligible advantage (the
   discrete-logarithm assumption) and $1/N_n$ is negligible, then every admissible family of
   impersonation adversaries has negligible advantage: the protocol is secure against direct
   attacks;
3. for all $n$ and $x$, the honest conversation $(g_n^k, c, cx + k)$, for $(k, c)$ uniform on
   $\mathbb{Z}/q_n \times C_n$, has the distribution of the simulated conversation
   $(g_n^s (y^c)^{-1}, c, s)$, for $(c, s)$ uniform on $C_n \times \mathbb{Z}/q_n$: the protocol is
   honest-verifier zero knowledge;
4. an eavesdropping adversary is an impersonation adversary whose two moves also take $Q_n$
   conversations; in the eavesdropping game they are honest conversations
   $(g_n^{k_i}, c_i, c_i x + k_i)$, with all $k_i \in \mathbb{Z}/q_n$ and $c_i \in C_n$ uniform and
   independent of each other and of $x$, $s$ and $c$, and the advantage is again the probability
   that the verifier accepts. From an eavesdropping adversary $A$ let $A'$ be the impersonation
   adversary with coins in $S_n \times (C_n \times \mathbb{Z}/q_n)^{Q_n}$ that runs $A$ on the
   simulated conversations $(g_n^{s_i} (y^{c_i})^{-1}, c_i, s_i)$ given by its coins, and $B'$ the
   discrete-logarithm algorithm made from $A'$ as $B$ is made from $A$. Take any class of admissible
   families of eavesdropping adversaries and any class of admissible families of discrete-logarithm
   algorithms with coins in $S_n \times (C_n \times \mathbb{Z}/q_n)^{Q_n} \times C_n \times C_n$,
   such that the algorithms $B'$ made from an admissible family form an admissible family. If every
   admissible family of these discrete-logarithm algorithms has negligible advantage and $1/N_n$ is
   negligible, then every admissible family of eavesdropping adversaries has negligible advantage:
   the protocol is secure against eavesdropping attacks.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017,
Theorem 19.1, and Section 19.1.1, Theorems 19.3 to 19.5. -/
theorem secure_against_direct_attacks (Q : ℕ → ℕ) :
    (∀ n (A : Impersonator (G n) (q n) (S n)),
      winProb (directAttackGame (hg n) (C n) A) ^ 2 -
          winProb (directAttackGame (hg n) (C n) A) / (C n).card ≤
        dlogAdvantage (q n) (g n) (rewindSolver (C n) A) ∧
      winProb (directAttackGame (hg n) (C n) A) ≤
        1 / (C n).card + √(dlogAdvantage (q n) (g n) (rewindSolver (C n) A))) ∧
    (∀ (AdmA : ((n : ℕ) → Impersonator (G n) (q n) (S n)) → Prop)
        (AdmB : ((n : ℕ) → G n → S n × C n × C n → ZMod (q n)) → Prop),
      (∀ A, AdmA A → AdmB fun n => rewindSolver (C n) (A n)) →
      AsymptoticallySecure
        (fun n (B : G n → S n × C n × C n → ZMod (q n)) => dlogAdvantage (q n) (g n) B) AdmB →
      NegligibleAdv (fun n => 1 / ((C n).card : ℝ)) →
      AsymptoticallySecure
        (fun n (A : Impersonator (G n) (q n) (S n)) => winProb (directAttackGame (hg n) (C n) A))
        AdmA) ∧
    (∀ n (x : ZMod (q n)),
      (uniformOfFintype (ZMod (q n) × C n)).map
          (fun kc => honestTranscript (g n) x (kc.1, kc.2)) =
        (uniformOfFintype (C n × ZMod (q n))).map fun cs =>
          simTranscript (g n) (gpow (g n) x) (cs.1, cs.2)) ∧
    (∀ (AdmE : ((n : ℕ) → Eavesdropper (G n) (q n) (Q n) (S n)) → Prop)
        (AdmB : ((n : ℕ) → G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n →
          ZMod (q n)) → Prop),
      (∀ A, AdmE A → AdmB fun n => rewindSolver (C n) ((A n).toImpersonator (g n) (C n))) →
      AsymptoticallySecure
        (fun n (B : G n → (S n × (Fin (Q n) → C n × ZMod (q n))) × C n × C n → ZMod (q n)) =>
          dlogAdvantage (q n) (g n) B) AdmB →
      NegligibleAdv (fun n => 1 / ((C n).card : ℝ)) →
      AsymptoticallySecure
        (fun n (A : Eavesdropper (G n) (q n) (Q n) (S n)) =>
          winProb (eavesdropGame (hg n) (C n) A)) AdmE) :=
  ⟨fun n A => ⟨sq_sub_div_card_le_dlogAdvantage_rewindSolver (hg n) (C n) A,
      winProb_directAttackGame_le (hg n) (C n) A⟩,
    fun AdmA AdmB hred hDL hN => directAttack_asymptoticallySecure hg C AdmA AdmB hred hDL hN,
    fun n x => map_honestTranscript_eq_map_simTranscript (hg n) (C n) x,
    fun AdmE AdmB hred hDL hN => eavesdrop_asymptoticallySecure hg C Q AdmE AdmB hred hDL hN⟩

end Asymptotic

end Cslib.Crypto.Identification.Schnorr
