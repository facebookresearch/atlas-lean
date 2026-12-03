/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Identification.Sigma
public import CSLibExt.Crypto.PublicKey.BitwiseEncryption

/-!
# Guessing impersonation against Sigma protocols

Let `P : SigmaProtocol X W K Cm Ch Z` be a Sigma protocol (`CSLibExt.Crypto.Identification.Sigma`)
whose set `Ch` of challenges is finite and nonempty, and let `sim : X → Ch → PMF (Cm × Z)` be a
per-challenge simulator whose outputs are always accepting: for every statement `x`, every
challenge `e` and every `(t, z)` in the support of `sim x e`, the verifier accepts `(t, e, z)`.
Boneh and Shoup's special honest-verifier zero knowledge (Definition 19.5) asks this of its
simulator; `SigmaProtocol.SpecialHVZK` (Damgård's definition) does not.

* `impersonationAttempt P A x`: an impersonator `A : X → PMF (Cm × (Ch → Z))` draws, from the
  statement `x` alone, a commitment `t` together with the answer `f c` it gives to each challenge
  `c`; the challenge `c` is uniform in `Ch` and independent of `(t, f)`; and `A` succeeds when the
  verifier accepts `(t, c, f c)`. Drawing the answers with the commitment is no restriction: coins
  that an adversary would use after seeing the challenge can be drawn in advance.
* `directAttackGame P G A` (Boneh and Shoup, Attack Game 18.1, for the identification scheme of a
  Sigma protocol with a key generator, Section 19.6): a statement–witness pair `(x, w)` is drawn
  from a distribution `G` on `X × W`, and `A` makes an attempt against `x`; it never sees `w`.
* `guessingImpersonator sim`: on the statement `x` it guesses a challenge `c₀` uniformly, draws
  `(t, z)` from `sim x c₀`, commits to `t` and answers `z` to every challenge, in particular to
  `c₀`. It uses the statement and the simulator only.
* `inv_card_le_winProb_impersonationAttempt` and `inv_card_le_winProb_directAttackGame`: when the
  outputs of `sim` are accepting, the guessing impersonator succeeds with probability at least
  `1 / |Ch|` against every statement, with a witness or not, and so in the direct-attack game for
  every key generator: on its guess, the conversation is an output of the simulator.
* `parallelRepetition P k` and `parallelRepetitionSim sim k` (Boneh and Shoup, Exercise 19.6):
  the `k`-fold parallel repetition, with coins in `Fin k → K` and challenges in `Fin k → Ch`, which
  accepts when every coordinate is accepted, and the simulator that runs `sim` on each coordinate
  independently (`Cslib.Crypto.PublicKey.Bitwise.piPMF`). Its outputs are accepting when those of
  `sim` are (`verify_of_mem_support_parallelRepetitionSim`), so the guessing impersonator built
  from it succeeds against the repetition with probability at least `1 / |Ch| ^ k`.
* `negligibleAdv_inv_card_of_asymptoticallySecure`: for families indexed by `n` of Sigma protocols
  `P n`, simulators `sim n` whose outputs are accepting and key generators `G n`, if a class of
  admissible families of impersonators contains the family of guessing impersonators and every
  admissible family has negligible advantage in the direct-attack game
  (`Framework.AsymptoticallySecure`), then `n ↦ 1 / |Ch n|` is negligible.
* `guessing_impersonator_succeeds` states these for families of Sigma protocols with perfect
  special honest-verifier zero-knowledge simulators (with finite nonempty coin sets `K n`) whose
  outputs are always accepting: the bounds against every statement and in the direct-attack game;
  security against direct attacks forces the challenge sets to be super-polynomially large; and
  for `k n`-fold parallel repetitions the advantage is at least `1 / |Ch n| ^ k n`, which security
  forces to be negligible. The bounds use only that the simulator's outputs are accepting. The
  class of admissible families is a parameter, as in `Framework.AsymptoticallySecure`, and that it
  contains the guessing family is a hypothesis: there is no cost model, so it stands for the
  efficiency of the guessing impersonator, which runs the simulator once (`k n` times against the
  repetition).

## References

* C. P. Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology 4 (1991),
  161–174 (the authentication protocol, and the fraudulent prover that guesses the exam `e` and
  succeeds with probability `2 ^ (-t)`).
* T. Attema, R. Cramer and L. Kohl, *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO 2021,
  Section 3.3 (a dishonest prover of a `k`-special-sound protocol that guesses `k - 1` challenges
  succeeds with probability `(k - 1) / N`; special soundness in the usual sense is the case
  `k = 2`) and Section 4 (repeating a protocol to decrease its knowledge error).
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023:
  Attack Game 18.1 (direct attacks), Definition 19.5 (special HVZK, with a simulator whose outputs
  are always accepting), Section 19.6 (identification schemes from Sigma protocols), Exercise 19.6
  (enlarging the challenge space by parallel repetition) and Exercise 19.7 (a dishonest prover
  succeeds with probability `1 / |C|`, so `|C|` must be super-poly).
-/

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Finset Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-! ### A lower bound on an average -/

-- If every game `F a`, for `a` in the support of `μ`, succeeds with probability at least `r`, so
-- does the game `μ.bind F` that draws `a` from `μ` and runs `F a`.
private theorem le_winProb_bind {α : Type*} (μ : PMF α) (F : α → PMF Bool) {r : ℝ}
    (h : ∀ a ∈ μ.support, r ≤ winProb (F a)) : r ≤ winProb (μ.bind F) := by
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (winProb_nonneg _)
  have hle : ENNReal.ofReal r ≤ (μ.bind F) true := by
    rw [PMF.bind_apply]
    calc ENNReal.ofReal r = ∑' a, μ a * ENNReal.ofReal r := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      _ ≤ ∑' a, μ a * F a true := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ μ.support
          · exact mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal (h a ha)) (μ a)
          · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]
  have := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  rwa [ENNReal.toReal_ofReal hr.le] at this

variable {X W K Cm Ch Z : Type*}

/-! ### Impersonation attempts and the direct-attack game -/

section Games

variable [Fintype Ch] [Nonempty Ch]

-- An attempt of the impersonator `A` against the statement `x`: `A` draws a commitment `t`
-- together with its answer `f c` to each challenge `c` from `A x`, which depends on the statement
-- alone; the challenge `c` is uniform in `Ch` and independent of `(t, f)`; and `A` succeeds when
-- the verifier of `P` accepts `(t, c, f c)`.
noncomputable def impersonationAttempt (P : SigmaProtocol X W K Cm Ch Z)
    (A : X → PMF (Cm × (Ch → Z))) (x : X) : PMF Bool :=
  (A x).bind fun tf => (uniformOfFintype Ch).map fun c => P.verify x tf.1 c (tf.2 c)

-- The direct-attack game (Boneh and Shoup, Attack Game 18.1) of the identification scheme of `P`
-- with key generator `G` (Section 19.6): a statement–witness pair `(x, w)` is drawn from `G`, and
-- the impersonator `A` makes an attempt against the statement `x`; it never sees the witness.
noncomputable def directAttackGame (P : SigmaProtocol X W K Cm Ch Z) (G : PMF (X × W))
    (A : X → PMF (Cm × (Ch → Z))) : PMF Bool :=
  G.bind fun xw => P.impersonationAttempt A xw.1

-- The guessing impersonator built from the per-challenge simulator `sim`: on the statement `x` it
-- guesses a challenge `c₀` uniformly, draws `(t, z)` from `sim x c₀`, commits to `t`, and answers
-- `z` to every challenge. It uses the statement and the simulator only.
noncomputable def guessingImpersonator (sim : X → Ch → PMF (Cm × Z)) (x : X) :
    PMF (Cm × (Ch → Z)) :=
  (uniformOfFintype Ch).bind fun c₀ => (sim x c₀).map fun tz => (tz.1, fun _ => tz.2)

/-! ### The guessing impersonator succeeds with probability at least `1 / |Ch|` -/

-- Against a statement `x` for which every output of the simulator is accepting, the guessing
-- impersonator succeeds with probability at least `1 / |Ch|`: whatever its guess `c₀` and its
-- simulated pair `(t, z)`, it succeeds when the challenge is `c₀`.
theorem inv_card_le_winProb_impersonationAttempt (P : SigmaProtocol X W K Cm Ch Z)
    {sim : X → Ch → PMF (Cm × Z)} {x : X}
    (hacc : ∀ e, ∀ tz ∈ (sim x e).support, P.verify x tz.1 e tz.2 = true) :
    1 / (Fintype.card Ch : ℝ) ≤
      winProb (P.impersonationAttempt (guessingImpersonator sim) x) := by
  classical
  rw [impersonationAttempt, guessingImpersonator, PMF.bind_bind]
  refine le_winProb_bind _ _ fun c₀ _ => ?_
  rw [PMF.bind_map]
  refine le_winProb_bind _ _ fun tz htz => ?_
  rw [Function.comp_apply, winProb_map_uniform]
  have hpos : 0 < (univ.filter fun c => P.verify x tz.1 c tz.2 = true).card :=
    card_pos.mpr ⟨c₀, mem_filter.mpr ⟨mem_univ _, hacc c₀ tz htz⟩⟩
  gcongr
  exact_mod_cast hpos

-- In the direct-attack game, for every key generator `G`, the guessing impersonator succeeds with
-- probability at least `1 / |Ch|` when every output of the simulator is accepting.
theorem inv_card_le_winProb_directAttackGame (P : SigmaProtocol X W K Cm Ch Z)
    {sim : X → Ch → PMF (Cm × Z)}
    (hacc : ∀ x e, ∀ tz ∈ (sim x e).support, P.verify x tz.1 e tz.2 = true) (G : PMF (X × W)) :
    1 / (Fintype.card Ch : ℝ) ≤ winProb (P.directAttackGame G (guessingImpersonator sim)) :=
  le_winProb_bind _ _ fun xw _ => P.inv_card_le_winProb_impersonationAttempt (hacc xw.1)

end Games

/-! ### Parallel repetition -/

-- The `k`-fold parallel repetition of `P` (Boneh and Shoup, Exercise 19.6): the prover runs `k`
-- copies of `P` with coins `κ i`, the challenge is a tuple `e` of `k` challenges, the answer to it
-- is the tuple of the copies' answers to the `e i`, and the verifier accepts when it accepts every
-- coordinate.
def parallelRepetition (P : SigmaProtocol X W K Cm Ch Z) (k : ℕ) :
    SigmaProtocol X W (Fin k → K) (Fin k → Cm) (Fin k → Ch) (Fin k → Z) where
  Rel := P.Rel
  commit x w κ i := P.commit x w (κ i)
  respond x w κ e i := P.respond x w (κ i) (e i)
  verify x t e z := decide (∀ i, P.verify x (t i) (e i) (z i) = true)

-- The simulator of the `k`-fold parallel repetition: on the challenges `e`, it runs `sim` on each
-- `e i` independently and outputs the tuples of the commitments and of the answers.
noncomputable def parallelRepetitionSim (sim : X → Ch → PMF (Cm × Z)) (k : ℕ) (x : X)
    (e : Fin k → Ch) : PMF ((Fin k → Cm) × (Fin k → Z)) :=
  (Cslib.Crypto.PublicKey.Bitwise.piPMF fun i => sim x (e i)).map fun tz =>
    (fun i => (tz i).1, fun i => (tz i).2)

-- The outputs of the repetition's simulator are accepting when those of `sim` are.
theorem verify_of_mem_support_parallelRepetitionSim (P : SigmaProtocol X W K Cm Ch Z)
    {sim : X → Ch → PMF (Cm × Z)}
    (hacc : ∀ x e, ∀ tz ∈ (sim x e).support, P.verify x tz.1 e tz.2 = true) (k : ℕ) :
    ∀ x e, ∀ tz ∈ (parallelRepetitionSim sim k x e).support,
      (P.parallelRepetition k).verify x tz.1 e tz.2 = true := by
  intro x e tz htz
  rw [parallelRepetitionSim, PMF.mem_support_map_iff] at htz
  obtain ⟨f, hf, rfl⟩ := htz
  rw [Cslib.Crypto.PublicKey.Bitwise.mem_support_piPMF] at hf
  simp only [parallelRepetition, decide_eq_true_eq]
  exact fun i => hacc x (e i) (f i) (hf i)

-- Against the `k`-fold parallel repetition, the guessing impersonator built from the repetition's
-- simulator succeeds in the direct-attack game with probability at least `1 / |Ch| ^ k`.
theorem inv_card_pow_le_winProb_directAttackGame_parallelRepetition [Fintype Ch] [Nonempty Ch]
    (P : SigmaProtocol X W K Cm Ch Z) {sim : X → Ch → PMF (Cm × Z)}
    (hacc : ∀ x e, ∀ tz ∈ (sim x e).support, P.verify x tz.1 e tz.2 = true) (k : ℕ)
    (G : PMF (X × W)) :
    1 / (Fintype.card Ch : ℝ) ^ k ≤
      winProb ((P.parallelRepetition k).directAttackGame G
        (guessingImpersonator (parallelRepetitionSim sim k))) := by
  have h := (P.parallelRepetition k).inv_card_le_winProb_directAttackGame
    (P.verify_of_mem_support_parallelRepetitionSim hacc k) G
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h

/-! ### Security requires many challenges -/

section Asymptotic

variable {X W K Cm Ch Z : ℕ → Type*} [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)]

-- If a class of admissible families of impersonators contains the family of guessing
-- impersonators built from simulators whose outputs are accepting, and every admissible family has
-- negligible advantage in the direct-attack game, then `n ↦ 1 / |Ch n|` is negligible.
theorem negligibleAdv_inv_card_of_asymptoticallySecure
    (P : (n : ℕ) → SigmaProtocol (X n) (W n) (K n) (Cm n) (Ch n) (Z n))
    {sim : (n : ℕ) → X n → Ch n → PMF (Cm n × Z n)} (G : (n : ℕ) → PMF (X n × W n))
    (hacc : ∀ n x e, ∀ tz ∈ (sim n x e).support, (P n).verify x tz.1 e tz.2 = true)
    (Adm : ((n : ℕ) → X n → PMF (Cm n × (Ch n → Z n))) → Prop)
    (hA : Adm fun n => guessingImpersonator (sim n))
    (hsec : AsymptoticallySecure
      (fun n (A : X n → PMF (Cm n × (Ch n → Z n))) => winProb ((P n).directAttackGame (G n) A))
      Adm) :
    NegligibleAdv fun n => 1 / (Fintype.card (Ch n) : ℝ) :=
  (hsec _ hA).mono fun n => (P n).inv_card_le_winProb_directAttackGame (hacc n) (G n)

/-- **Generic guessing impersonation against Sigma protocols.** For each $n \in \mathbb{N}$ let
$P_n$ be a Sigma protocol for a relation between statements $x \in X_n$ and witnesses
$w \in W_n$: from $(x, w)$ and coins in a finite nonempty set $K_n$ the prover computes a
commitment $t$, the verifier sends a challenge $c$ from a finite nonempty set $C_n$, the prover
answers $z$, and the verifier accepts or rejects $(t, c, z)$ as a function of $x$. Let $S_n$ map
a statement $x$ and a challenge $e$ to a distribution $S_n(x, e)$ on commitment–answer pairs, such
that $P_n$ is perfect special honest-verifier zero knowledge with the simulator $S_n$ (for every
$(x, w)$ in the relation and every challenge $e$, the prover's commitment and answer to $e$, with
uniform coins, have the distribution $S_n(x, e)$), and such that the outputs of $S_n$ are always
accepting: for every statement $x$, challenge $e$ and pair $(t, z)$ that $S_n(x, e)$ can output,
the verifier accepts $(t, e, z)$. An impersonator $A$ maps a statement $x$ to a distribution
$A(x)$ on pairs $(t, f)$ of a commitment $t$ and answers $f(c)$ to the challenges $c$. In an
attempt against $x$, $(t, f)$ is drawn from $A(x)$ and $c$ uniformly from $C_n$, independently,
and $A$ succeeds when the verifier accepts $(t, c, f(c))$. In the direct-attack game with key
generator $G_n$, a distribution on $X_n \times W_n$, a pair $(x, w)$ is drawn from $G_n$ and $A$
makes an attempt against $x$; the advantage of $A$ is its success probability in this game. The
guessing impersonator, on $x$, draws $c_0$ uniformly from $C_n$ and $(t, z)$ from $S_n(x, c_0)$,
commits to $t$ and answers $z$ to every challenge: it uses $x$ and $S_n$ only, never a witness.
The $k$-fold parallel repetition of $P_n$ runs $k$ copies of the prover on coins in $K_n^k$, its
challenges are the tuples $e \in C_n^k$, and it accepts a conversation when the verifier of $P_n$
accepts each of its $k$ coordinates; its guessing impersonator draws $e$ uniformly from $C_n^k$
and the pairs $(t_i, z_i)$ independently from the $S_n(x, e_i)$. A function of $n$ is negligible
when for every $j$ it is at most $1/n^j$ for all large $n$. Then:

1. for every $n$ and every statement $x \in X_n$, the guessing impersonator succeeds in an attempt
   against $x$ with probability at least $1/|C_n|$;
2. for every $n$, its advantage in the direct-attack game with key generator $G_n$ is at least
   $1/|C_n|$;
3. take any class of admissible families $(A_n)_n$ of impersonators that contains the family of
   guessing impersonators. If every admissible family has negligible advantage, that is, the
   protocols are secure against direct attacks by admissible families, then $n \mapsto 1/|C_n|$
   is negligible: the challenge sets are super-polynomially large;
4. for every $k : \mathbb{N} \to \mathbb{N}$ and every $n$, the guessing impersonator against the
   $k(n)$-fold parallel repetition of $P_n$ has advantage at least $1/|C_n|^{k(n)}$ in its
   direct-attack game with key generator $G_n$; and for any class of admissible families of
   impersonators against these repetitions that contains the family of their guessing
   impersonators, if every admissible family has negligible advantage, then
   $n \mapsto 1/|C_n|^{k(n)}$ is negligible: the numbers $|C_n|^{k(n)}$ of challenges of the
   repetitions are super-polynomially large.

There is no cost model: the class of admissible families stands for the efficient ones, and that
it contains the guessing family stands for the efficiency of the guessing impersonator, which runs
the simulator once, or $k(n)$ times against the repetition.

Source: C. P. Schnorr, *Efficient Signature Generation by Smart Cards*, Journal of Cryptology 4
(1991), 161–174 (the fraudulent prover that guesses the challenge).

Source: T. Attema, R. Cramer and L. Kohl, *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
2021, Sections 3.3 and 4.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Attack Game 18.1, Definition 19.5, Section 19.6 and Exercises 19.6 and 19.7. -/
theorem guessing_impersonator_succeeds [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (P : (n : ℕ) → SigmaProtocol (X n) (W n) (K n) (Cm n) (Ch n) (Z n))
    (sim : (n : ℕ) → X n → Ch n → PMF (Cm n × Z n)) (G : (n : ℕ) → PMF (X n × W n))
    (hsim : ∀ n, (P n).SpecialHVZK (sim n) ∧
      ∀ x e, ∀ tz ∈ (sim n x e).support, (P n).verify x tz.1 e tz.2 = true) :
    (∀ n x, 1 / (Fintype.card (Ch n) : ℝ) ≤
      winProb ((P n).impersonationAttempt (guessingImpersonator (sim n)) x)) ∧
    (∀ n, 1 / (Fintype.card (Ch n) : ℝ) ≤
      winProb ((P n).directAttackGame (G n) (guessingImpersonator (sim n)))) ∧
    (∀ Adm : ((n : ℕ) → X n → PMF (Cm n × (Ch n → Z n))) → Prop,
      Adm (fun n => guessingImpersonator (sim n)) →
      AsymptoticallySecure
        (fun n (A : X n → PMF (Cm n × (Ch n → Z n))) => winProb ((P n).directAttackGame (G n) A))
        Adm →
      NegligibleAdv fun n => 1 / (Fintype.card (Ch n) : ℝ)) ∧
    ∀ k : ℕ → ℕ,
      (∀ n, 1 / (Fintype.card (Ch n) : ℝ) ^ k n ≤
        winProb (((P n).parallelRepetition (k n)).directAttackGame (G n)
          (guessingImpersonator (parallelRepetitionSim (sim n) (k n))))) ∧
      ∀ Adm : ((n : ℕ) → X n →
          PMF ((Fin (k n) → Cm n) × ((Fin (k n) → Ch n) → Fin (k n) → Z n))) → Prop,
        Adm (fun n => guessingImpersonator (parallelRepetitionSim (sim n) (k n))) →
        AsymptoticallySecure
          (fun n (A : X n → PMF ((Fin (k n) → Cm n) × ((Fin (k n) → Ch n) → Fin (k n) → Z n))) =>
            winProb (((P n).parallelRepetition (k n)).directAttackGame (G n) A)) Adm →
        NegligibleAdv fun n => 1 / (Fintype.card (Ch n) : ℝ) ^ k n := by
  refine ⟨fun n x => (P n).inv_card_le_winProb_impersonationAttempt fun e => (hsim n).2 x e,
    fun n => (P n).inv_card_le_winProb_directAttackGame (hsim n).2 (G n),
    fun Adm hA hsec =>
      negligibleAdv_inv_card_of_asymptoticallySecure P G (fun n => (hsim n).2) Adm hA hsec,
    fun k => ⟨fun n =>
      (P n).inv_card_pow_le_winProb_directAttackGame_parallelRepetition (hsim n).2 (k n) (G n),
      fun Adm hA hsec => ?_⟩⟩
  refine (negligibleAdv_inv_card_of_asymptoticallySecure (fun n => (P n).parallelRepetition (k n))
    G (fun n => (P n).verify_of_mem_support_parallelRepetitionSim (hsim n).2 (k n)) Adm hA
    hsec).mono fun n => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

end Asymptotic

end Cslib.Crypto.Identification.SigmaProtocol
