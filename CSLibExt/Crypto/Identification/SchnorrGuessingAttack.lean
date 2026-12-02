/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Identification.SchnorrSecurity

/-!
# A guessing impersonator against Schnorr identification

Let `G` be a commutative group with decidable equality, `q ≥ 1` and `g ∈ G` (for instance a
generator of a cyclic group of prime order `q`, the setting of Schnorr identification), with
exponents in `ZMod q` (`gpow g a = g ^ a.val`), and let `C ⊆ ZMod q` be a nonempty set of
challenges. The secret key is `x ∈ ZMod q`, the public key is `y = g ^ x`, and the verifier accepts
a conversation `(t, c, z)` for the public key `y` when `g ^ z * (y ^ c)⁻¹ = t` (`Schnorr.Accepts`);
its challenge `c` is uniform in `C`. Impersonation adversaries are those of
`CSLibExt.Crypto.Identification.SchnorrSecurity`: an `Impersonator G q S` with coins in a finite
nonempty type `S` commits to `commit y s` from the public key `y` and its coins `s`, and answers a
challenge `c` with `respond y s c`.

* `impersonationAttempt g C A y`: one attempt of `A` to impersonate the owner of the public key
  `y`. The coins `s` and the challenge `c ∈ C` are uniform and independent, and `A` succeeds when
  the verifier accepts `(commit y s, c, respond y s c)`; the success probability is Schnorr's
  success rate of `A` for `y`.
* `directAttackGame_eq_bind_impersonationAttempt`: for `g ^ q = 1`, the direct-attack game
  `directAttackGame` of `SchnorrSecurity` (Boneh and Shoup, Attack Game 18.1) draws the secret key
  `x` uniformly and makes one attempt against `y = g ^ x`.
* `guessingImpersonator g C`: its coins are a guess `c₀ ∈ C` of the challenge and an answer
  `z ∈ ZMod q`. On the public key `y` it prepares the simulated conversation
  `simTranscript g y (c₀, z) = (g ^ z * (y ^ c₀)⁻¹, c₀, z)`, sends its commitment, and answers `z`
  to every challenge. When the challenge is `c₀` the conversation is accepting by construction
  (`accepts_guessingImpersonator`), so it succeeds with probability at least `1 / |C|` against
  every public key (`inv_card_le_winProb_impersonationAttempt`), and so, for `g ^ q = 1`, in the
  direct-attack game (`inv_card_le_winProb_directAttackGame`). It is given explicitly: there is no
  cost model, so no running time is stated.
* `guessing_impersonator_succeeds`: for families indexed by `n` of groups, numbers `q n ≥ 1`,
  elements `g n` with `g n ^ q n = 1` and nonempty challenge sets `C n`, the guessing impersonator
  succeeds with probability at least `1 / |C n|`, against every public key and in the
  direct-attack game. Security against direct attacks, for any class of admissible families of
  impersonation adversaries that contains the family of guessing impersonators, makes its success
  probability, and so `1 / |C n|`, negligible: security requires the number `|C n|` of challenges
  to be super-polynomial. The class of admissible families is a parameter, as in
  `Framework.AsymptoticallySecure`, and that it contains the guessing family is a hypothesis: it
  stands for the polynomial running time of the guessing impersonator.
  `guessing_impersonator_succeeds_two_pow` restates it for `|C n| = 2 ^ (k n * n)` with
  `k : ℕ → ℝ`, where the bounds are `2 ^ (-(k n * n))`.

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
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_prod)

/-! ### Impersonation attempts and the direct-attack game -/

-- The verifier's check is decidable when equality in the group is.
instance instDecidableAccepts {G : Type*} [CommGroup G] [DecidableEq G] {q : ℕ} (g y I : G)
    (r s : ZMod q) : Decidable (Accepts g y I r s) :=
  inferInstanceAs (Decidable (gpow g s * (gpow y r)⁻¹ = I))

-- Drawing `a` and then `b` uniformly is drawing the pair `(a, b)` uniformly.
theorem bind_map_uniform {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map (f a)) =
      (uniformOfFintype (α × β)).map fun p => f p.1 p.2 := by
  rw [← uniformOfFintype_prod α β, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

section Concrete

variable {G : Type*} [CommGroup G] {q : ℕ}

-- The guessing impersonator: its coins are a guess `c₀ ∈ C` of the challenge and an answer
-- `z ∈ ZMod q`. On the public key `y` it sends the commitment `g ^ z * (y ^ c₀)⁻¹` of the simulated
-- conversation `simTranscript g y (c₀, z)`, and it answers `z` to every challenge.
def guessingImpersonator (g : G) (C : Finset (ZMod q)) : Impersonator G q (C × ZMod q) where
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
    (A : Impersonator G q S) (y : G) : PMF Bool :=
  (uniformOfFintype (S × C)).map fun sc =>
    decide (Accepts g y (A.commit y sc.1) sc.2 (A.respond y sc.1 sc.2))

-- The direct-attack game draws the secret key `x` uniformly and makes one attempt against the
-- public key `g ^ x`: its verifier, that of `sigma q g`, decides `Accepts`.
theorem directAttackGame_eq_bind_impersonationAttempt [NeZero q] {g : G} (hg : g ^ q = 1)
    (C : Finset (ZMod q)) [Nonempty C] (A : Impersonator G q S) :
    directAttackGame hg C A =
      (uniformOfFintype (ZMod q)).bind fun x => impersonationAttempt g C A (gpow g x) := by
  rw [directAttackGame]
  simp only [impersonationAttempt]
  rw [bind_map_uniform, bind_map_uniform,
    ← uniformOfFintype_map_equiv (Equiv.prodAssoc (ZMod q) S C), PMF.map_comp]
  rfl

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
theorem inv_card_le_winProb_directAttackGame [NeZero q] {g : G} (hg : g ^ q = 1)
    (C : Finset (ZMod q)) [Nonempty C] :
    1 / (C.card : ℝ) ≤ winProb (directAttackGame hg C (guessingImpersonator g C)) := by
  rw [directAttackGame_eq_bind_impersonationAttempt, winProb_bind, tsum_fintype]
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
  [∀ n, NeZero (q n)] {g : (n : ℕ) → G n} (hg : ∀ n, g n ^ q n = 1)
  (C : (n : ℕ) → Finset (ZMod (q n))) [∀ n, Nonempty (C n)]

/-- **A guessing impersonator against Schnorr identification.** For each $n \in \mathbb{N}$ let
$G_n$ be a commutative group, $q_n \ge 1$ a natural number and $g_n \in G_n$ with $g_n^{q_n} = 1$
(for instance a generator of a cyclic group $G_n$ of prime order $q_n$), and let
$C_n \subseteq \mathbb{Z}/q_n$ be a nonempty set of $N_n = |C_n|$ challenges; for $h \in G_n$ and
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
   $u$ with probability at least $1/N_n$;
2. for every $n$, its advantage is at least $1/N_n$;
3. take any class of admissible families $(A_n)_n$ of impersonation adversaries with coins in
   $C_n \times \mathbb{Z}/q_n$ that contains the family of guessing impersonators. If every
   admissible family has negligible advantage, that is, the protocol is secure against direct
   attacks by admissible families, then $n \mapsto 1/N_n$ is negligible: the number $N_n$ of
   challenges is super-polynomial.

For $N_n = 2^{k(n) n}$ the bounds are $2^{-k(n) n}$, and security requires $2^{k(n) n}$ to be
super-polynomial. The guessing impersonator is given explicitly. There is no cost model: the class
of admissible families stands for the efficient ones, and that it contains the guessing family
stands for the polynomial running time of the guessing impersonator.

Source: C. P. Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology 4
(1991), 161–174, Section 2; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, Sections 19.1 and 19.1.1. -/
theorem guessing_impersonator_succeeds :
    (∀ n (u : G n), 1 / ((C n).card : ℝ) ≤
      winProb (impersonationAttempt (g n) (C n) (guessingImpersonator (g n) (C n)) u)) ∧
    (∀ n, 1 / ((C n).card : ℝ) ≤
      winProb (directAttackGame (hg n) (C n) (guessingImpersonator (g n) (C n)))) ∧
    ∀ Adm : ((n : ℕ) → Impersonator (G n) (q n) (C n × ZMod (q n))) → Prop,
      Adm (fun n => guessingImpersonator (g n) (C n)) →
      AsymptoticallySecure
        (fun n (A : Impersonator (G n) (q n) (C n × ZMod (q n))) =>
          winProb (directAttackGame (hg n) (C n) A)) Adm →
      NegligibleAdv fun n => 1 / ((C n).card : ℝ) :=
  ⟨fun n u => inv_card_le_winProb_impersonationAttempt (g n) (C n) u,
    fun n => inv_card_le_winProb_directAttackGame (hg n) (C n),
    fun _ hA hsec => (hsec _ hA).mono fun n => inv_card_le_winProb_directAttackGame (hg n) (C n)⟩

-- The page's form: for `|C n| = 2 ^ (k n * n)` with `k : ℕ → ℝ`, the bounds are
-- `2 ^ (-(k n * n))`, and security requires `2 ^ (-(k n * n))` to be negligible.
theorem guessing_impersonator_succeeds_two_pow (k : ℕ → ℝ)
    (hC : ∀ n, ((C n).card : ℝ) = 2 ^ (k n * n)) :
    (∀ n (u : G n), 1 / (2 : ℝ) ^ (k n * n) ≤
      winProb (impersonationAttempt (g n) (C n) (guessingImpersonator (g n) (C n)) u)) ∧
    (∀ n, 1 / (2 : ℝ) ^ (k n * n) ≤
      winProb (directAttackGame (hg n) (C n) (guessingImpersonator (g n) (C n)))) ∧
    ∀ Adm : ((n : ℕ) → Impersonator (G n) (q n) (C n × ZMod (q n))) → Prop,
      Adm (fun n => guessingImpersonator (g n) (C n)) →
      AsymptoticallySecure
        (fun n (A : Impersonator (G n) (q n) (C n × ZMod (q n))) =>
          winProb (directAttackGame (hg n) (C n) A)) Adm →
      NegligibleAdv fun n => 1 / (2 : ℝ) ^ (k n * n) := by
  obtain ⟨h₁, h₂, h₃⟩ := guessing_impersonator_succeeds hg C
  simp only [hC] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Asymptotic

end Cslib.Crypto.Identification.Schnorr
