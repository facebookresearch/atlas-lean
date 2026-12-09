/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA.FermatFactoring
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted

open Polynomial Cslib.Crypto.PublicKey.Assumptions

/-- **Fermat factoring of RSA moduli with close primes.** For an RSA key with distinct primes
$p,q$ and modulus $N=pq$, the gap $(p+q)/2-\sqrt N$ is strictly positive and strictly less than
$(p-q)^2/(8\sqrt N)$. If the primes are odd and $|p-q|<2N^{1/4}$, then
$A=\lceil\sqrt N\rceil=(p+q)/2$, the roots of $X^2-2AX+N$ over $\mathbb Z$, counted with
multiplicity, are $p,q$, and the first step of Fermat's method returns their ordered pair.
Consequently this algorithm wins `factorGame` with probability one for every distribution
supported on such keys and every nonempty finite coin type.

The same `fermatFactor` function is computable by a fixed deterministic multi-stack Turing
machine in time polynomial in the binary input length, hence polynomial in $\log N$.
Input uses Mathlib's binary natural-number encoding; output uses its product encoding of
two binary natural numbers. The time bound covers all natural inputs.

Source: B. de Weger, "Cryptanalysis of RSA with Small Prime Difference", Applicable Algebra in
Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3. -/
public theorem_wanted fermat_factoring_close_primes :
    (∀ key : Key,
      0 < ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) ∧
        ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) <
          ((key.p : ℝ) - key.q) ^ 2 / (8 * √(key.n : ℝ))) ∧
    (∀ (key : Key) (hp : Odd key.p) (hq : Odd key.q)
      (hclose : |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)),
      (⌈√(key.n : ℝ)⌉₊ : ℝ) = ((key.p : ℝ) + key.q) / 2 ∧
        (X ^ 2 - C (2 * (⌈√(key.n : ℝ)⌉₊ : ℤ)) * X + C (key.n : ℤ)).roots =
          {(key.p : ℤ), (key.q : ℤ)} ∧
        fermatFactor key.n = (min key.p key.q, max key.p key.q)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S] (gen : PMF Key)
      (hgen : ∀ key ∈ gen.support, Odd key.p ∧ Odd key.q ∧
        |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)),
      factorGame gen (fun N (_ : S) => fermatFactor N) = PMF.pure true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime Computability.encodeNat
      (Computability.encodingProd Computability.encodingNatBool
        Computability.encodingNatBool).encode fermatFactor)

end Cslib.Crypto.PublicKey.RSA.FermatFactoringWanted
