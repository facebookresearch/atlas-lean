/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import CSLibExt.Crypto.Framework.Negligible

/-!
# CSLib's asymptotic PRG security as asymptotic security of the PRG game

CSLib states asymptotic security of a family of generators, `Cslib.Crypto.PRG.Family.Secure`
(Boneh and Shoup, Definition 3.1, for Attack Game 3.1), as superpolynomial decay in Mathlib's
sense, `Asymptotics.SuperpolynomialDecay atTop (fun n => (n : ℝ))`, of the advantage of every
admissible adversary family: the characterization of negligible functions in Boneh and Shoup,
Theorem 2.11. The framework of `CSLibExt.Crypto.Framework.Asymptotic` states asymptotic security,
`Cslib.Crypto.Framework.AsymptoticallySecure`, as `NegligibleAdv`: a bound by a rational
negligible function (Katz and Lindell, Definition 3.4).

* `Cslib.Crypto.PRG.Family.secure_iff_asymptoticallySecure`: the two notions agree on the PRG
  game, for every class of admissible adversary families. The advantage of Attack Game 3.1 is an
  absolute value, so it is nonnegative, and for nonnegative functions `NegligibleAdv` is
  superpolynomial decay (`Cslib.Crypto.Framework.negligibleAdv_iff_superpolynomialDecay`).

The admissible class is passed through unchanged, and every adversary type `Output n → PMF Bool`
is inhabited, so neither side is vacuous for the class of all adversary families. The framework's
reductions (`AsymptoticallySecure.of_reduction`) therefore prove CSLib's `Secure`, and CSLib's
results, such as `Family.not_secure_of_bitstring_stretch`, hold for `AsymptoticallySecure`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 2.3.1 (Definition 2.5 and Theorem 2.11) and Section 3.1 (Attack Game 3.1 and
  Definition 3.1).
* J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 2nd ed., CRC Press, 2014,
  Section 3.1 (Definition 3.4).
-/

@[expose] public section

namespace Cslib.Crypto.PRG.Family

open Cslib.Crypto.Framework

/-- **CSLib's asymptotic PRG security is asymptotic security of the PRG game.** A family of
generators `G` is `Secure` against a class of admissible adversary families, so that the advantage
of every admissible family decays superpolynomially, exactly when it is `AsymptoticallySecure`
for the advantage `(G n).advantage` and the same class, so that the advantage of every admissible
family is a negligible advantage. -/
theorem secure_iff_asymptoticallySecure {Seed Output : ℕ → Type*}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, Fintype (Output n)] [∀ n, Nonempty (Output n)]
    (G : Family Seed Output) (Admissible : (∀ n, Adversary (Output n)) → Prop) :
    G.Secure Admissible ↔
      AsymptoticallySecure (fun n A => (G n).advantage A) Admissible := by
  exact forall_congr' fun A =>
    imp_congr_right fun _ =>
      (negligibleAdv_iff_superpolynomialDecay
        (Filter.Eventually.of_forall fun n => (G n).advantage_nonneg (A n))).symm

end Cslib.Crypto.PRG.Family
