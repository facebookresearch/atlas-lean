/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Identification.Schnorr

/-!
# A guessing impersonator against Schnorr identification

Let `G` be a commutative group with decidable equality, `q ≥ 1` and `g ∈ G` (for instance a
generator of a cyclic group of prime order `q`, the setting of Schnorr identification), with
exponents in `ZMod q` (`gpow g a = g ^ a.val`), and let `C ⊆ ZMod q` be a nonempty set of
challenges. The secret key is `x ∈ ZMod q`, the public key is `y = g ^ x`, and the verifier accepts
a conversation `(t, c, z)` for the public key `y` when `g ^ z * (y ^ c)⁻¹ = t` (`Schnorr.Accepts`);
its challenge `c` is uniform in `C`. Adversaries are deterministic functions of uniform coins in a
finite nonempty type `S`.

* `ImpersonationAdversary G q S`: from the public key `y` and its coins `s` it commits to
  `commit y s`, and it answers a challenge `c` with `respond y s c`; it never sees the secret key.
* `impersonationAttempt g C A y`: one attempt of `A` to impersonate the owner of the public key
  `y`. The coins `s` and the challenge `c ∈ C` are uniform and independent, and `A` succeeds when
  the verifier accepts `(commit y s, c, respond y s c)`; the success probability is Schnorr's
  success rate of `A` for `y`.
* `impersonationGame g C A` (the direct-attack game of Boneh and Shoup, Attack Game 18.1): the
  secret key `x` is uniform, and `A` makes one attempt against `y = g ^ x`.
* `guessingImpersonator g C`: its coins are a guess `c₀ ∈ C` of the challenge and an answer
  `z ∈ ZMod q`. On the public key `y` it prepares the simulated conversation
  `simTranscript g y (c₀, z) = (g ^ z * (y ^ c₀)⁻¹, c₀, z)`, sends its commitment, and answers `z`
  to every challenge. When the challenge is `c₀` the conversation is accepting by construction
  (`accepts_guessingImpersonator`), so it succeeds with probability at least `1 / |C|` against
  every public key (`inv_card_le_winProb_impersonationAttempt`), and so in the direct-attack game
  (`inv_card_le_winProb_impersonationGame`). It is given explicitly: there is no cost model, so no
  running time is stated.
* `guessing_impersonator_succeeds`: for families indexed by `n` of groups, numbers `q n ≥ 1`,
  elements `g n` and sets `C n` of `2 ^ (k n * n)` challenges, the guessing impersonator succeeds
  with probability at least `2 ^ (-(k n * n))`, against every public key and in the direct-attack
  game. Security against direct attacks, for any class of admissible families of impersonation
  adversaries that contains the family of guessing impersonators, makes its success probability,
  and so `2 ^ (-(k n * n))`, negligible: security requires the number `2 ^ (k n * n)` of challenges
  to be super-polynomial. The class of admissible families is a parameter, as in
  `Framework.AsymptoticallySecure`, and that it contains the guessing family is a hypothesis: it
  stands for the polynomial running time of the guessing impersonator.

## References

* C. P. Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology 4 (1991),
  161–174, Section 2, p. 164 (the authentication protocol, and the fraudulent prover that guesses
  the exam `e` and succeeds with probability `2 ^ (-t)`).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023:
  Section 2.3.1 (Definitions 2.5 and 2.6, negligible and super-poly functions), Section 18.3
  (Attack Game 18.1 and Definition 18.2, security against direct attacks), Section 19.1 (Schnorr's
  identification protocol, Figure 19.1) and Section 19.1.1 (the simulator of Theorem 19.4, and the
  discussion after Theorem 19.5: an adversary that bets on the challenge wins with advantage
  `1 / |C|`, so `|C|` must be super-poly).
-/

@[expose] public section

namespace Cslib.Crypto.Identification.Schnorr

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-! ### Impersonation attempts and the direct-attack game -/

-- The verifier's check is decidable when equality in the group is.
instance instDecidableAccepts {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} (g y I : G)
    (r s : ZMod q) : Decidable (Accepts g y I r s) :=
  inferInstanceAs (Decidable (gpow g s * (gpow y r)⁻¹ = I))

-- An impersonation adversary with coins in `S` (Boneh and Shoup, Attack Game 18.1): on the public
-- key `y` and its coins `s` it sends the commitment `commit y s`, and it answers a challenge `c`
-- with `respond y s c`.
structure ImpersonationAdversary (G : Type*) (q : ℕ) (S : Type*) where
  commit : G → S → G
  respond : G → S → ZMod q → ZMod q

section Concrete

variable {G : Type*} [CommGroup G] {q : ℕ}

-- The guessing impersonator: its coins are a guess `c₀ ∈ C` of the challenge and an answer
-- `z ∈ ZMod q`. On the public key `y` it sends the commitment `g ^ z * (y ^ c₀)⁻¹` of the simulated
-- conversation `simTranscript g y (c₀, z)`, and it answers `z` to every challenge.
def guessingImpersonator (g : G) (C : Finset (ZMod q)) :
    ImpersonationAdversary G q (C × ZMod q) where
  commit y ω := (simTranscript g y ((ω.1 : ZMod q), ω.2)).1
  respond y ω _ := (simTranscript g y ((ω.1 : ZMod q), ω.2)).2.2

-- When the challenge is the guess `c₀`, the conversation `(g ^ z * (y ^ c₀)⁻¹, c₀, z)` of the
-- guessing impersonator is accepting by construction.
theorem accepts_guessingImpersonator (g y : G) (C : Finset (ZMod q)) (ω : C × ZMod q) :
    Accepts g y ((guessingImpersonator g C).commit y ω) ω.1
      ((guessingImpersonator g C).respond y ω ω.1) :=
  rfl

variable [DecidableEq G] {S : Type*} [Fintype S] [Nonempty S]

-- One attempt of `A` to impersonate the owner of the public key `y`, with challenges uniform in
-- `C`: the coins `s` of `A` and the challenge `c ∈ C` are uniform and independent, and `A`
-- succeeds when the verifier accepts `(A.commit y s, c, A.respond y s c)`.
noncomputable def impersonationAttempt (g : G) (C : Finset (ZMod q)) [Nonempty C]
    (A : ImpersonationAdversary G q S) (y : G) : PMF Bool :=
  (uniformOfFintype (S × C)).map fun sc =>
    decide (Accepts g y (A.commit y sc.1) sc.2 (A.respond y sc.1 sc.2))

-- The direct-attack game (Boneh and Shoup, Attack Game 18.1) with challenges uniform in `C`: the
-- secret key `x` is uniform in `ZMod q`, and `A` makes one attempt against the public key
-- `y = g ^ x`.
noncomputable def impersonationGame [NeZero q] (g : G) (C : Finset (ZMod q)) [Nonempty C]
    (A : ImpersonationAdversary G q S) : PMF Bool :=
  (uniformOfFintype (ZMod q)).bind fun x => impersonationAttempt g C A (gpow g x)

/-! ### The guessing impersonator succeeds with probability at least `1 / |C|` -/

-- Against every public key, the guessing impersonator succeeds with probability at least
-- `1 / |C|`: for each of its coins `(c₀, z)` it succeeds on the challenge `c₀`.
theorem inv_card_le_winProb_impersonationAttempt [NeZero q] (g : G) (C : Finset (ZMod q))
    [Nonempty C] (y : G) :
    1 / (C.card : ℝ) ≤ winProb (impersonationAttempt g C (guessingImpersonator g C) y) := by
  classical
  rw [impersonationAttempt, winProb_map_uniform, Fintype.card_prod, Fintype.card_coe]
  set W := univ.filter fun sc : (C × ZMod q) × C =>
    decide (Accepts g y ((guessingImpersonator g C).commit y sc.1) sc.2
      ((guessingImpersonator g C).respond y sc.1 sc.2)) = true
  have hW : Fintype.card (C × ZMod q) ≤ W.card := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun ω => (ω, ω.1)) (fun ω _ => ?_) fun ω _ ω' _ h => ?_
    · simpa [W] using accepts_guessingImpersonator g y C ω
    · exact (Prod.ext_iff.1 h).1
  have hS : (0 : ℝ) < Fintype.card (C × ZMod q) := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < C.card := by
    exact_mod_cast card_pos.mpr (nonempty_coe_sort.mp ‹Nonempty C›)
  have hW' : (Fintype.card (C × ZMod q) : ℝ) ≤ W.card := by exact_mod_cast hW
  rw [Nat.cast_mul, div_le_div_iff₀ hC (mul_pos hS hC)]
  nlinarith

-- In the direct-attack game, the guessing impersonator succeeds with probability at least
-- `1 / |C|`, by averaging the bound for each public key.
theorem inv_card_le_winProb_impersonationGame [NeZero q] (g : G) (C : Finset (ZMod q))
    [Nonempty C] :
    1 / (C.card : ℝ) ≤ winProb (impersonationGame g C (guessingImpersonator g C)) := by
  rw [impersonationGame, winProb_bind, tsum_fintype]
  have hone : ∑ x : ZMod q, ((uniformOfFintype (ZMod q)) x).toReal = 1 := by
    have h := (uniformOfFintype (ZMod q)).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun x _ => PMF.apply_ne_top _ x, h, ENNReal.toReal_one]
  calc 1 / (C.card : ℝ) = ∑ x : ZMod q, ((uniformOfFintype (ZMod q)) x).toReal * (1 / C.card) := by
        rw [← sum_mul, hone, one_mul]
    _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (inv_card_le_winProb_impersonationAttempt g C _) ENNReal.toReal_nonneg

end Concrete

/-! ### Security requires a super-polynomial challenge space -/

section Asymptotic

variable {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)] {q : ℕ → ℕ}
  [∀ n, NeZero (q n)] (g : (n : ℕ) → G n) (C : (n : ℕ) → Finset (ZMod (q n)))
  [∀ n, Nonempty (C n)] (k : ℕ → ℕ)

/-- **A guessing impersonator against Schnorr identification.** For each $n \in \mathbb{N}$ let
$G_n$ be a commutative group, $q_n \ge 1$ a natural number and $g_n \in G_n$ (for instance a
generator of a cyclic group $G_n$ of prime order $q_n$), let $k : \mathbb{N} \to \mathbb{N}$, and
let $C_n \subseteq \mathbb{Z}/q_n$ be a set of $2^{k(n) n}$ challenges; for $h \in G_n$ and
$a \in \mathbb{Z}/q_n$ write $h^a$ for $h^{\bar a}$, where $\bar a$ is the representative of $a$ in
$\{0, \dots, q_n - 1\}$. In Schnorr identification the secret key is $x \in \mathbb{Z}/q_n$, the
public key is $u = g_n^x$, and the verifier accepts a conversation $(t, c, z)$ for a public key $u$
when $g_n^z (u^c)^{-1} = t$. An impersonation adversary $A$ with coins in a finite nonempty set
$S_n$ maps a public key $u \in G_n$ and coins $s \in S_n$ to a commitment $A_1(u, s) \in G_n$, and
a challenge $c$ to an answer $A_2(u, s, c) \in \mathbb{Z}/q_n$. In an attempt against $u$, the
coins $s$ and the challenge $c \in C_n$ are uniform and independent, and $A$ succeeds when the
verifier accepts $(A_1(u, s), c, A_2(u, s, c))$ for $u$; in the direct-attack game the secret key
$x$ is uniform too, independent of them, and $A$ makes an attempt against $u = g_n^x$; the
advantage of $A$ is its success probability in this game. The guessing impersonator has coins
$(c_0, z) \in C_n \times \mathbb{Z}/q_n$, a guess of the challenge and an answer: it sends the
simulated commitment $t = g_n^z (u^{c_0})^{-1}$ and answers $z$ to every challenge. A function of
$n$ is negligible when for every $j$ it is at most $1/n^j$ for all large $n$. Then:

1. for every $n$ and every $u \in G_n$, the guessing impersonator succeeds in an attempt against
   $u$ with probability at least $2^{-k(n) n}$;
2. for every $n$, its advantage is at least $2^{-k(n) n}$;
3. take any class of admissible families $(A_n)_n$ of impersonation adversaries with coins in
   $C_n \times \mathbb{Z}/q_n$ that contains the family of guessing impersonators. If every
   admissible family has negligible advantage, that is, the protocol is secure against direct
   attacks by admissible families, then $n \mapsto 2^{-k(n) n}$ is negligible: the number
   $2^{k(n) n}$ of challenges is super-polynomial.

The guessing impersonator is given explicitly. There is no cost model: the class of admissible
families stands for the efficient ones, and that it contains the guessing family stands for the
polynomial running time of the guessing impersonator.

Source: C. P. Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology 4
(1991), 161–174, Section 2; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, Sections 19.1 and 19.1.1. -/
theorem guessing_impersonator_succeeds (hC : ∀ n, (C n).card = 2 ^ (k n * n)) :
    (∀ n (u : G n), 1 / (2 : ℝ) ^ (k n * n) ≤
      winProb (impersonationAttempt (g n) (C n) (guessingImpersonator (g n) (C n)) u)) ∧
    (∀ n, 1 / (2 : ℝ) ^ (k n * n) ≤
      winProb (impersonationGame (g n) (C n) (guessingImpersonator (g n) (C n)))) ∧
    ∀ Adm : ((n : ℕ) → ImpersonationAdversary (G n) (q n) (C n × ZMod (q n))) → Prop,
      Adm (fun n => guessingImpersonator (g n) (C n)) →
      AsymptoticallySecure
        (fun n (A : ImpersonationAdversary (G n) (q n) (C n × ZMod (q n))) =>
          winProb (impersonationGame (g n) (C n) A)) Adm →
      NegligibleAdv fun n => 1 / (2 : ℝ) ^ (k n * n) := by
  have hcard : ∀ n, ((C n).card : ℝ) = 2 ^ (k n * n) := fun n => by
    rw [hC n, Nat.cast_pow, Nat.cast_ofNat]
  have hgame : ∀ n, 1 / (2 : ℝ) ^ (k n * n) ≤
      winProb (impersonationGame (g n) (C n) (guessingImpersonator (g n) (C n))) := fun n => by
    simpa [hcard n] using inv_card_le_winProb_impersonationGame (g n) (C n)
  refine ⟨fun n u => ?_, hgame, fun Adm hA hsec => (hsec _ hA).mono hgame⟩
  simpa [hcard n] using inv_card_le_winProb_impersonationAttempt (g n) (C n) u

end Asymptotic

end Cslib.Crypto.Identification.Schnorr
