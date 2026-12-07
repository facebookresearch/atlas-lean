/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Index

/-!
# Decisional composite residuosity

The challenge is a unit modulo $N^2$. In the residue world the sampler raises a uniform unit
to the $N$th power. Its support consists exactly of the $N$th residues, and each receives the
same mass (`mem_support_dcrChallenge_true_iff`, `dcrChallenge_true_apply_pow_eq`). In the
other world the sampler returns a uniform unit, not just a nonresidue.
`DCRAssumption` uses the framework's distinguishing advantage and asymptotic security. It
requires each modulus in the generator's support to be a product of distinct odd primes of the
same bit length. These constraints are the ones in Katz and Lindell's Proposition 15.6, whose
first conclusion is $\gcd(N, \varphi(N)) = 1$; that conclusion is not formalized here. The
generator and the class of admissible adversary families are parameters: no prime-sampling
algorithm, growth rate for the modulus, or polynomial-time model is imposed.

The experiment follows `GoldwasserMicali.qrExp` and `Assumptions.factorGame` in returning a Boolean
law and sampling the public input before running the adversary. Here the public input is only
the modulus and a challenge; neither of those other experiments samples these two challenge laws.

## References

* Pascal Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
  Advances in Cryptology – EUROCRYPT '99, LNCS 1592, Springer, 1999, pp. 223–238,
  Section 2, Definition 1 and Conjecture 1. Paillier introduces the decision problem as residues
  versus nonresidues.
* Jonathan Katz and Yehuda Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press,
  2021, Section 15.2, Proposition 15.6 (p. 530: distinct odd primes of equal bit length),
  and Section 15.2.2, Definition 15.10 (p. 533: uniform powers versus uniform units relative to
  a modulus generator). The roadmap uses these laws but requires valid moduli throughout the
  support and does not require `n`-bit factors at parameter `n` or prescribe a generator's
  running time.
-/

public section

namespace Cslib.Crypto.PublicKey.CompositeResiduosity

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

/-- **DCR challenge law.** For positive `N`, sample a uniform unit $r$ modulo $N^2$ and return
$r^N$ in world `true`, or $r$ itself in world `false` (Katz and Lindell, Definition 15.10).
Paillier's Section 2, Definition 1 calls the units of the form $r^N$ the $N$th residues. -/
noncomputable def dcrChallenge (N : ℕ+) (b : Bool) : PMF (ZMod ((N : ℕ) ^ 2))ˣ :=
  if b then (uniformOfFintype _).map (· ^ (N : ℕ)) else uniformOfFintype _

/-- **Sampling a DCR residue challenge.** For positive `N`, the residue challenge law is the
law of the $N$th power of a uniform unit modulo $N^2$. -/
theorem dcrChallenge_true_eq_map_pow (N : ℕ+) :
    dcrChallenge N true = (uniformOfFintype (ZMod ((N : ℕ) ^ 2))ˣ).map (· ^ (N : ℕ)) := by
  simp [dcrChallenge]

/-- **Residue challenge support.** For positive `N`, a unit is in the support of the residue
challenge exactly if it has an `N`th root among the units modulo `N²`. -/
theorem mem_support_dcrChallenge_true_iff (N : ℕ+) (z : (ZMod ((N : ℕ) ^ 2))ˣ) :
    z ∈ (dcrChallenge N true).support ↔ ∃ r : (ZMod ((N : ℕ) ^ 2))ˣ, r ^ (N : ℕ) = z := by
  rw [dcrChallenge_true_eq_map_pow, PMF.mem_support_map_iff]
  simp [PMF.mem_support_iff, uniformOfFintype_apply]

/-- **Equal masses of residues.** For positive `N`, two `N`th powers of units modulo `N²`
have the same probability in the residue world. -/
theorem dcrChallenge_true_apply_pow_eq (N : ℕ+) (r s : (ZMod ((N : ℕ) ^ 2))ˣ) :
    dcrChallenge N true (r ^ (N : ℕ)) = dcrChallenge N true (s ^ (N : ℕ)) := by
  classical
  rw [dcrChallenge_true_eq_map_pow]
  let f := powMonoidHom (α := (ZMod ((N : ℕ) ^ 2))ˣ) (N : ℕ)
  change ((uniformOfFintype _).map f) (f r) = ((uniformOfFintype _).map f) (f s)
  have mass (z : (ZMod ((N : ℕ) ^ 2))ˣ) : ((uniformOfFintype _).map f) z =
      ((Finset.univ.filter fun u => f u = z).card : ℝ≥0∞) *
        (Fintype.card (ZMod ((N : ℕ) ^ 2))ˣ : ℝ≥0∞)⁻¹ := by
    simp only [PMF.map_apply, tsum_fintype, uniformOfFintype_apply, eq_comm (a := z),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [mass, mass, MonoidHom.card_fiber_eq_of_mem_range f ⟨r, rfl⟩ ⟨s, rfl⟩]

/-- **Mass in the uniform-unit world.** For positive `N`, every unit modulo `N²` has probability
one divided by the number of units. -/
theorem dcrChallenge_false_apply (N : ℕ+) (z : (ZMod ((N : ℕ) ^ 2))ˣ) :
    dcrChallenge N false z = (Fintype.card (ZMod ((N : ℕ) ^ 2))ˣ : ℝ≥0∞)⁻¹ := by
  simp [dcrChallenge]

/-- **DCR experiment.** Draw a positive modulus `N` from `gen` and a challenge `z` from
`dcrChallenge N b`, then return the Boolean output law of `D N z`. The tester is given the
modulus and the challenge, but not the modulus's factors or the world bit `b`. -/
noncomputable def dcrExp (gen : PMF ℕ+) (D : (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool)
    (b : Bool) : PMF Bool :=
  gen.bind fun N => (dcrChallenge N b).bind (D N)

/-- **DCR experiment with a modulus distribution.** For any generator `gen` on positive moduli,
bind the generator to the challenge law at its output `N` and bind that law to the tester `D N`. -/
theorem dcrExp_eq_bind (gen : PMF ℕ+) (D : (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool)
    (b : Bool) : dcrExp gen D b = gen.bind (fun N => (dcrChallenge N b).bind (D N)) := by
  simp only [dcrExp]

/-- **DCR experiment at a fixed modulus.** If the generator always returns the same positive
`N`, the experiment samples the challenge for that modulus and runs `D N` on it. -/
theorem dcrExp_pure (N : ℕ+) (D : (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) (b : Bool) :
    dcrExp (PMF.pure N) D b = (dcrChallenge N b).bind (D N) := by
  rw [dcrExp, PMF.pure_bind]

/-- **Decisional composite residuosity (DCR) assumption.** For each security parameter `n`,
every modulus `N` in the support of `gen n` must be a product of distinct odd primes of equal
binary bit length. Every family of randomized Boolean distinguishers admitted by `Admissible`
must have negligible absolute difference in acceptance probabilities between the uniform
`N`th-residue world (`true`) and the uniform-unit world (`false`), with `N` sampled from `gen n`
in each world. A distinguisher at parameter `n` receives only `N` and the challenge.
The intended admissible class consists of probabilistic polynomial-time families; it is supplied
by the caller. If the class is empty, only the support restriction remains.
This is the relative hardness statement of Katz and Lindell's Definition 15.10, with the
modulus condition of their Proposition 15.6 imposed throughout the support rather than a
prescribed factor length `n` with a negligible failure probability. -/
def DCRAssumption (gen : ℕ → PMF ℕ+)
    (Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop) : Prop :=
  (∀ n, ∀ N ∈ (gen n).support, ∃ p q : ℕ,
    (N : ℕ) = p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p.size = q.size) ∧
  AsymptoticallySecure (fun n D => advantage (dcrExp (gen n) D true) (dcrExp (gen n) D false))
    Admissible

/-- **Introducing the DCR assumption.** If every supported modulus at every parameter is a
product of distinct odd primes of equal bit length, and the two DCR experiments satisfy
`AsymptoticallySecure` for the admissible class, then the generator satisfies `DCRAssumption`
for that class. -/
theorem DCRAssumption.of_asymptoticallySecure {gen : ℕ → PMF ℕ+}
    {Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop}
    (hmoduli : ∀ n, ∀ N ∈ (gen n).support, ∃ p q : ℕ,
      (N : ℕ) = p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p.size = q.size)
    (hsecurity : AsymptoticallySecure
      (fun n D => advantage (dcrExp (gen n) D true) (dcrExp (gen n) D false)) Admissible) :
    DCRAssumption gen Admissible :=
  ⟨hmoduli, hsecurity⟩

/-- **Moduli under the DCR assumption.** Each modulus in the generator's support at any
parameter is a product of distinct odd primes of equal binary bit length. -/
theorem DCRAssumption.modulus_factors {gen : ℕ → PMF ℕ+}
    {Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop}
    (h : DCRAssumption gen Admissible) (n : ℕ) {N : ℕ+} (hN : N ∈ (gen n).support) :
    ∃ p q : ℕ, (N : ℕ) = p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p.size = q.size :=
  h.1 n N hN

/-- **Asymptotic security under DCR.** Under the DCR assumption, the pair of experiments using
`gen` has negligible distinguishing advantage against the supplied admissible families, in
`AsymptoticallySecure` form. -/
theorem DCRAssumption.asymptoticallySecure {gen : ℕ → PMF ℕ+}
    {Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop}
    (h : DCRAssumption gen Admissible) :
    AsymptoticallySecure (fun n D => advantage (dcrExp (gen n) D true) (dcrExp (gen n) D false))
      Admissible :=
  h.2

end Cslib.Crypto.PublicKey.CompositeResiduosity
