/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-!
# Modular Schur numbers modulo two

## References

* Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular Generalizations of
  Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 1. We derive the odd and even
  cases from their Corollaries 2 and 7, respectively.
-/

namespace MetaMathlibExt

/-- **Modular Schur numbers modulo $2$.** For all positive integers $k$ and $l$, the modular
Schur number $S_2(k, l)$ equals $0$ when $l$ is odd and equals $1$ when $l$ is even.

The source quotes this result from its reference [4], Chappelon, Revuelta Marchena and Sanz
Domínguez, *Modular Schur numbers* (2013).

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 1
(`integers-2025-A62-thm-1`). -/
public theorem modularSchurNumber_two (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 2] → modularSchurNumber 2 k l = 0) ∧
      (l ≡ 0 [MOD 2] → modularSchurNumber 2 k l = 1) := by
  constructor
  · exact (modularSchurNumber_eq_zero_iff 2 k l (by decide) hk hl).mpr
  · intro heven
    have hnot : ¬ l ≡ 1 [MOD 2] := by
      intro hodd
      exact (by decide : ¬ (0 : ℕ) ≡ 1 [MOD 2]) (heven.symm.trans hodd)
    exact modularSchurNumber_prime_pow_eq 2 1 k l Nat.prime_two (by decide) hl hnot hk

end MetaMathlibExt
