/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.NumberTheory.MillerRabin
public import CSLibExt.Crypto.PublicKey.RSA
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.RandomPrimeGeneration

open MillerRabin
open scoped ENNReal

/-- The integers with exactly `n` binary digits. -/
def bitInterval (n : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (n - 1)) (2 ^ n)

/-- For `n ≥ 2`, this bijective parametrization samples all odd `n`-bit integers uniformly. -/
noncomputable def candidate (n : ℕ) : PMF ℕ := by
  letI : NeZero (2 ^ (n - 2)) := ⟨by positivity⟩
  exact (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (n - 2)))).map
    (fun i => 2 ^ (n - 1) + 2 * i.val + 1)

/-- Independent uniform bases in `1, …, p - 1`; the unused case `p ≤ 1` is totalized. -/
noncomputable def bases (n p : ℕ) : PMF (List ℕ) := by
  classical
  exact if h : 1 < p then
    letI : NeZero (p - 1) := ⟨by omega⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin (p - 1))).map
      (fun a => List.ofFn (fun i => (a i).val + 1))
  else PMF.pure []

/-- Stop at the first passing candidate, with at most `k` trials.
The charge counts Miller–Rabin modular multiplications and `n + 1` sampling primitives
per trial. Comparisons, decomposition and control flow are excluded from this charge. -/
noncomputable def generate (n : ℕ) : ℕ → PMF (TimeM ℕ (Option ℕ))
  | 0 => PMF.pure ⟨none, 0⟩
  | k + 1 => (candidate n).bind fun p => (bases n p).bind fun a =>
      let test := millerRabin p a
      let cost := test.time + n + 1
      if test.ret then PMF.pure ⟨some p, cost⟩
      else (generate n k).map fun r => ⟨r.ret, cost + r.time⟩

/-- Two independent bounded runs, retaining raw factors even if they coincide or are composite.
One further multiplication is charged when both runs return a factor. -/
noncomputable def rsaFactors (n : ℕ) : PMF (TimeM ℕ (Option (ℕ × ℕ))) :=
  (generate n (3 * n ^ 2)).bind fun r =>
    (generate n (3 * n ^ 2)).map fun s =>
      match r.ret, s.ret with
      | some p, some q => ⟨some (p, q), r.time + s.time + 1⟩
      | _, _ => ⟨none, r.time + s.time⟩

/-- The raw modulus, without treating probable prime factors as certified RSA keys. -/
noncomputable def rsaModulus (n : ℕ) : PMF (Option ℕ) :=
  (rsaFactors n).map fun r => r.ret.map fun pq => pq.1 * pq.2

/-- A quadratic price per counted primitive, plus a quartic overhead allowance per trial.
Exact uniform sampling by rejection is priced by its expected bit cost. -/
def schoolbookCharge (n trials time : ℕ) : ℕ :=
  (n + 1) ^ 2 * (time + trials * (n + 1) ^ 2)

/-- **Random prime generation with Miller–Rabin.** On unary input `1ⁿ`, draw at most `3n²`
independent uniform odd `n`-bit candidates, test each with `n` independent uniform bases in
`1, …, p - 1`, and return the first passing candidate. Composite output has probability at
most `3n² 4⁻ⁿ ≤ 3n² 2⁻ⁿ`. Assuming the stated prime-density bound among all `n`-bit integers
above a threshold `n₀ ≥ 3`, failure has probability at most `exp (-n)`. Every prime in these
intervals is odd, so restricting to odd candidates preserves the density lower bound.

The operation charge is polynomial in the unary input length. The quadratic schoolbook
price and quartic per-trial overhead allowance give a polynomial bit-work charge;
uniform sampling is a primitive in the operation model and has expected polynomial bit cost
when implemented by rejection. These are explicit cost models, not verified physical timings.

Two independent runs give raw RSA factors with composite-factor probability at most
`6n² 4⁻ⁿ` and missing-output probability at most `2 exp (-n)`. Equal factors are not resampled:
a union bound over the two candidate lists bounds collision probability by
`9n⁴ / 2^(n-2)`. Thus failure to obtain factors of a certified `RSA.Key` additionally includes
this collision term, separately from missing output. Distinct prime outputs support
`RSA.Key.ofTotient` for any exponents
satisfying its totient condition; the modulus is their product. The two-run charge remains
polynomial. No probabilistic witness-count estimate is assumed as a hypothesis.

Sources: J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press,
2020; D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*,
3rd ed., Addison-Wesley, 1997. -/
theorem_wanted randomPrimeGeneration_guarantees (n₀ : ℕ) (hthreshold : 3 ≤ n₀)
    (hdensity : ∀ n, n₀ ≤ n →
      (1 : ℝ) / (3 * n) ≤
        ((bitInterval n).filter Nat.Prime).card / ((bitInterval n).card : ℝ)) :
    ∀ n, n₀ ≤ n →
      let μ := generate n (3 * n ^ 2)
      let ρ := rsaFactors n
      let ε := (3 : ℝ≥0∞) * n ^ 2 * ((4 : ℝ≥0∞)⁻¹) ^ n
      let δ := ENNReal.ofReal (Real.exp (-(n : ℝ)))
      let κ := (9 : ℝ≥0∞) * n ^ 4 / (2 : ℝ≥0∞) ^ (n - 2)
      μ.toOuterMeasure {r | ∃ p, r.ret = some p ∧ ¬ p.Prime} ≤ ε ∧
      ε ≤ (3 : ℝ≥0∞) * n ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ n ∧
      μ.toOuterMeasure {r | r.ret = none} ≤ δ ∧
      (∀ r ∈ μ.support, r.time ≤ 12 * n ^ 4 ∧
        schoolbookCharge n (3 * n ^ 2) r.time ≤ 15 * (n + 1) ^ 6) ∧
      (∀ r ∈ μ.support, ∀ p, r.ret = some p →
        p ∈ bitInterval n ∧ p % 2 = 1) ∧
      ρ.toOuterMeasure {r | ∃ p q, r.ret = some (p, q) ∧
        (¬ p.Prime ∨ ¬ q.Prime)} ≤ 2 * ε ∧
      ρ.toOuterMeasure {r | r.ret = none} ≤ 2 * δ ∧
      ρ.toOuterMeasure {r | ∃ p, r.ret = some (p, p)} ≤ κ ∧
      ρ.toOuterMeasure {r | ∃ p q, r.ret = some (p, q) ∧
        ¬ ∃ key : Cslib.Crypto.PublicKey.RSA.Key,
          key.p = p ∧ key.q = q ∧ key.n = p * q} ≤ 2 * ε + κ ∧
      (∀ r ∈ ρ.support, r.time ≤ 24 * n ^ 4 + 1 ∧
        schoolbookCharge n (6 * n ^ 2) r.time ≤ 31 * (n + 1) ^ 6) ∧
      (∀ r ∈ ρ.support, ∀ p q, r.ret = some (p, q) →
        ∀ e d, ∀ hp : p.Prime, ∀ hq : q.Prime, ∀ hpq : p ≠ q,
        ∀ hed : e * d ≡ 1 [MOD Nat.totient (p * q)],
        let key := Cslib.Crypto.PublicKey.RSA.Key.ofTotient p q e d hp hq hpq hed
        key.p = p ∧ key.q = q ∧ key.n = p * q) ∧
      (rsaModulus n).toOuterMeasure {m | m = none} ≤ 2 * δ

end Cslib.Algorithms.Lean.RandomPrimeGeneration

end
