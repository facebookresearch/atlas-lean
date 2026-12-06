/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Schnorr
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Cslib.Crypto.Identification.Schnorr

open Cslib.Crypto.PublicKey
open Cslib.Algorithms.Lean

/-- The guessing impersonator fixes `c` before the verifier's challenge, samples an independent
uniform response `z`, sends the commitment of `simTranscript g y (c, z)`, and answers with `z`.
The verifier samples its challenge uniformly from the nonempty finite set `C`. -/
noncomputable def guessingGame {G : Type*} [CommGroup G] {q : ℕ} [NeZero q]
    (g y : G) (C : Finset (ZMod q)) (hC : C.Nonempty) (c : ZMod q) : PMF Bool := by
  classical
  exact (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).bind fun z =>
    (Cslib.Probability.PMF.uniformOfFinset C hC).map fun r =>
      decide (Accepts g y (simTranscript g y (c, z)).1 r z)

/-- Primitive costs on the chosen representations. Each charge includes the primitive's
representation and call overhead. `communication t r z` charges sending commitment `t`,
reading challenge `r`, and sending the stored response `z`. -/
structure GuessingCosts (G : Type*) (q : ℕ) where
  /-- Cost of modular exponentiation on the given base and exponent. -/
  exponentiation : G → ZMod q → ℕ
  /-- Cost of group inversion on the given element. -/
  inversion : G → ℕ
  /-- Cost of group multiplication on the given elements. -/
  multiplication : G → G → ℕ
  /-- Cost of communicating the commitment, challenge and response. -/
  communication : G → ZMod q → ZMod q → ℕ

/-- Execute the guessing attack in an explicit primitive-cost model. The costed guess is
generated before the costed uniform sample. Two exponentiations, an inversion and a
multiplication construct the commitment, which is then communicated with the stored response.
`TimeM.bind` accumulates the charge of each executed primitive. Pure projections, pairing and
sequencing are free; their implementation overhead is included in the primitive charges. -/
def guessingRun {G : Type*} [CommGroup G] {q : ℕ} (cost : GuessingCosts G q)
    (g y : G) (guess sample : TimeM ℕ (ZMod q)) (r : ZMod q) :
    TimeM ℕ (G × ZMod q) :=
  TimeM.bind guess fun c =>
  TimeM.bind sample fun z =>
  TimeM.bind ⟨gpow g z, cost.exponentiation g z⟩ fun a =>
  TimeM.bind ⟨gpow y c, cost.exponentiation y c⟩ fun b =>
  TimeM.bind ⟨b⁻¹, cost.inversion b⟩ fun bInv =>
  TimeM.bind ⟨a * bInv, cost.multiplication a bInv⟩ fun t =>
  TimeM.bind ⟨(), cost.communication t r z⟩ fun _ =>
    ⟨(t, z), 0⟩

/-- The costed run returns the simulated commitment and stored response. If every primitive
call costs at most `B`, the seven executed calls cost at most `7 * B`. -/
theorem guessingRun_spec {G : Type*} [CommGroup G] {q : ℕ} [NeZero q]
    (cost : GuessingCosts G q) (g y : G) (guess sample : TimeM ℕ (ZMod q))
    (r : ZMod q) (B : ℕ) (hguess : guess.time ≤ B) (hsample : sample.time ≤ B)
    (hpow : ∀ a e, cost.exponentiation a e ≤ B)
    (hinv : ∀ a, cost.inversion a ≤ B)
    (hmul : ∀ a b, cost.multiplication a b ≤ B)
    (hcomm : ∀ t r z, cost.communication t r z ≤ B) :
    (guessingRun cost g y guess sample r).ret =
      ((simTranscript g y (guess.ret, sample.ret)).1, sample.ret) ∧
    (guessingRun cost g y guess sample r).time ≤ 7 * B := by
  constructor
  · rfl
  · have h₁ := hpow g sample.ret
    have h₂ := hpow y guess.ret
    have h₃ := hinv (gpow y guess.ret)
    have h₄ := hmul (gpow g sample.ret) (gpow y guess.ret)⁻¹
    have h₅ := hcomm (gpow g sample.ret * (gpow y guess.ret)⁻¹) r sample.ret
    simp only [guessingRun, TimeM.bind] at ⊢
    omega

/-- Polynomial costs for the individual primitives give a polynomial cost for the execution,
uniformly over public group elements, challenges and supported sampler outcomes. -/
theorem guessingRun_polynomial (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    (cost : (n : ℕ) → GuessingCosts (G n) (q n))
    (guess : (n : ℕ) → TimeM ℕ (ZMod (q n)))
    (sampler : (n : ℕ) → PMF (TimeM ℕ (ZMod (q n)))) (p : Polynomial ℕ)
    (hguess : ∀ n, (guess n).time ≤ p.eval n)
    (hsample : ∀ n s, s ∈ (sampler n).support → s.time ≤ p.eval n)
    (hpow : ∀ n a e, (cost n).exponentiation a e ≤ p.eval n)
    (hinv : ∀ n a, (cost n).inversion a ≤ p.eval n)
    (hmul : ∀ n a b, (cost n).multiplication a b ≤ p.eval n)
    (hcomm : ∀ n t r z, (cost n).communication t r z ≤ p.eval n) :
    ∃ P : Polynomial ℕ, ∀ n (a b : G n) (r : ZMod (q n))
        (s : TimeM ℕ (ZMod (q n))), s ∈ (sampler n).support →
      (guessingRun (cost n) a b (guess n) s r).ret =
        ((simTranscript a b ((guess n).ret, s.ret)).1, s.ret) ∧
      (guessingRun (cost n) a b (guess n) s r).time ≤ P.eval n := by
  refine ⟨p + p + p + p + p + p + p, ?_⟩
  intro n a b r s hs
  obtain ⟨hout, htime⟩ := guessingRun_spec (cost n) a b (guess n) s r (p.eval n)
    (hguess n) (hsample n s hs) (hpow n) (hinv n) (hmul n) (hcomm n)
  refine ⟨hout, ?_⟩
  simp only [Polynomial.eval_add]
  omega

/-- **A guessing impersonator against Schnorr identification.** For each security parameter `n`,
let the nonempty challenge set `C n` have size `2 ^ (k n * n)`. Generate the advance guess
`(guess n).ret ∈ C n`, sample an independent uniform `z`, send
`t = g ^ z * (y ^ (guess n).ret)⁻¹`, and reply `z`. A matching challenge always accepts, and
the success probability is at least `1 / |C n| = 2 ^ (-(k n * n))`.

The runtime conclusion uses the explicit primitive-cost execution `guessingRun`. Only guess
generation, uniform sampling, exponentiation, inversion, multiplication and communication
are assumed efficient, each bounded by `p.eval n`. One common polynomial bound entails no
loss of generality, since finitely many polynomial bounds can be added. `sampler` records the
uniform response and its elapsed cost, including representation overhead; its marginal is
exactly uniform and every supported execution satisfies the sampling bound. The run computes
the commitment through the group primitives and accumulates their individual charges.
`guessingRun_polynomial` derives a polynomial bound from its seven executed calls for the whole
attack in this cost model. These assumptions express efficient representations and an efficient
exact uniform sampler; no concrete Turing-machine implementation is asserted.

If this attack's success has superpolynomial decay, then `|C n| / n ^ d` tends to infinity for
every natural `d`. Thus security against polynomial-time impersonators requires a
superpolynomial challenge space. Nonemptiness and primitive efficiency are explicit conditions;
primality, a generator, and knowledge of a discrete logarithm are unnecessary for this attack.

Source: C. P. Schnorr, "Efficient Signature Generation by Smart Cards",
Journal of Cryptology 4 (1991), 161–174. -/
theorem_wanted guessingImpersonator (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (g y : (n : ℕ) → G n)
    (C : (n : ℕ) → Finset (ZMod (q n))) (hC : ∀ n, (C n).Nonempty)
    (guess : (n : ℕ) → TimeM ℕ (ZMod (q n)))
    (hc : ∀ n, (guess n).ret ∈ C n) (k : ℕ → ℝ)
    (hcard : ∀ n, ((C n).card : ℝ) = (2 : ℝ) ^ (k n * (n : ℝ)))
    (cost : (n : ℕ) → GuessingCosts (G n) (q n))
    (sampler : (n : ℕ) → PMF (TimeM ℕ (ZMod (q n))))
    (hsampler : ∀ n, (sampler n).map TimeM.ret =
      Cslib.Probability.PMF.uniformOfFintype (ZMod (q n)))
    (p : Polynomial ℕ)
    (hguess : ∀ n, (guess n).time ≤ p.eval n)
    (hsample : ∀ n s, s ∈ (sampler n).support → s.time ≤ p.eval n)
    (hpow : ∀ n a e, (cost n).exponentiation a e ≤ p.eval n)
    (hinv : ∀ n a, (cost n).inversion a ≤ p.eval n)
    (hmul : ∀ n a b, (cost n).multiplication a b ≤ p.eval n)
    (hcomm : ∀ n t r z, (cost n).communication t r z ≤ p.eval n) :
    (∀ n (z : ZMod (q n)), Accepts (g n) (y n)
      (simTranscript (g n) (y n) ((guess n).ret, z)).1 (guess n).ret z) ∧
    (∀ n, 1 / ((C n).card : ℝ) = (2 : ℝ) ^ (-(k n * (n : ℝ))) ∧
      (2 : ℝ) ^ (-(k n * (n : ℝ))) ≤
        (guessingGame (g n) (y n) (C n) (hC n) (guess n).ret true).toReal) ∧
    (∃ P : Polynomial ℕ, ∀ n (a b : G n) (r : ZMod (q n))
        (s : TimeM ℕ (ZMod (q n))), s ∈ (sampler n).support →
      (guessingRun (cost n) a b (guess n) s r).ret =
        ((simTranscript a b ((guess n).ret, s.ret)).1, s.ret) ∧
      (guessingRun (cost n) a b (guess n) s r).time ≤ P.eval n) ∧
    (Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
      (fun n => (guessingGame (g n) (y n) (C n) (hC n) (guess n).ret true).toReal) →
      ∀ d : ℕ, Filter.Tendsto (fun n => ((C n).card : ℝ) / (n : ℝ) ^ d)
        Filter.atTop Filter.atTop)

end Cslib.Crypto.Identification.Schnorr

end
