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

/-!
# Decisional composite residuosity

The challenge is a unit modulo $N^2$. In the residue world it is uniform on the set of $N$th
powers of units; in the other world it is uniform on **all** units, not just nonresidues.
`DCRAssumption` uses the framework's distinguishing advantage and asymptotic security. It
requires each modulus in the generator's support to be a product of distinct odd primes of the
same bit length. The generator and the class of admissible adversary families are parameters:
no prime-sampling algorithm, growth rate for the modulus, or polynomial-time model is imposed.

The experiment follows `GoldwasserMicali.qrExp` and `Assumptions.factorGame` in returning a Boolean
law and sampling the public input before running the adversary. Here the public input is only
the modulus and a challenge; neither of those other experiments samples these two challenge laws.

## References

* Pascal Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity Classes*,
  Advances in Cryptology – EUROCRYPT '99, LNCS 1592, Springer, 1999, pp. 223–238,
  Section 2, Definition 1 and Conjecture 1. The game here uses a uniform unit in the second
  world, whereas Paillier introduces the decision problem as residues versus nonresidues.
-/

public section

namespace Cslib.Crypto.PublicKey.CompositeResiduosity

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFinset uniformOfFintype)
open scoped ENNReal

private noncomputable def powers (N : ℕ+) : Finset (ZMod ((N : ℕ) ^ 2))ˣ := by
  classical
  exact Finset.univ.image (fun r => r ^ (N : ℕ))

private theorem powers_nonempty (N : ℕ+) : (powers N).Nonempty := by
  classical
  exact Finset.univ_nonempty.image _

/-- **DCR challenge law.** For a positive modulus `N`, in world `true` sample uniformly from
all units `z` modulo `N²` of the form `r ^ N` for a unit `r` modulo `N²` (Paillier, Section 2,
Definition 1). In world `false` sample uniformly from all units modulo `N²`, including those
that are `N`th powers. -/
noncomputable def dcrChallenge (N : ℕ+) (b : Bool) : PMF (ZMod ((N : ℕ) ^ 2))ˣ :=
  if b then uniformOfFinset (powers N) (powers_nonempty N) else uniformOfFintype _

/-- **Residue challenge support.** For positive `N`, a unit is in the support of the residue
challenge exactly if it has an `N`th root among the units modulo `N²`. -/
theorem mem_support_dcrChallenge_true_iff (N : ℕ+) (z : (ZMod ((N : ℕ) ^ 2))ˣ) :
    z ∈ (dcrChallenge N true).support ↔ ∃ r : (ZMod ((N : ℕ) ^ 2))ˣ, r ^ (N : ℕ) = z := by
  simp [dcrChallenge, powers]

/-- **Equal masses of residues.** For positive `N`, two `N`th powers of units modulo `N²`
have the same probability in the residue world. -/
theorem dcrChallenge_true_apply_pow_eq (N : ℕ+) (r s : (ZMod ((N : ℕ) ^ 2))ˣ) :
    dcrChallenge N true (r ^ (N : ℕ)) = dcrChallenge N true (s ^ (N : ℕ)) := by
  classical
  have hmem (x : (ZMod ((N : ℕ) ^ 2))ˣ) : x ^ (N : ℕ) ∈ powers N :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  simp [dcrChallenge, hmem]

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
This is the residue-versus-uniform-unit formulation of Paillier's DCR assumption (Section 2,
Definition 1 and Conjecture 1). -/
def DCRAssumption (gen : ℕ → PMF ℕ+)
    (Admissible : (ℕ → (N : ℕ+) → (ZMod ((N : ℕ) ^ 2))ˣ → PMF Bool) → Prop) : Prop :=
  (∀ n, ∀ N ∈ (gen n).support, ∃ p q : ℕ,
    (N : ℕ) = p * q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ p.size = q.size) ∧
  AsymptoticallySecure (fun n D => advantage (dcrExp (gen n) D true) (dcrExp (gen n) D false))
    Admissible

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
