/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ModularSchurNumbers
import MathlibExt.Combinatorics.Additive.ModularSchurNumberPrime
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-!
# Modular Schur numbers modulo 3

For positive `k` and `l`, the modular Schur number modulo 3 vanishes when
`l ≡ 1 [MOD 3]`. Otherwise it is 1 for one color and 2 for at least two colors.

## References

* Jourdan D’orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular Generalizations of
  Schur Numbers*, INTEGERS 25 (2025), Article A62, pp. 1–19, Theorem 2 (p. 3).
  The proof uses Corollaries 2 and 8 (pp. 5 and 12).
  https://math.colgate.edu/~integers/z62/z62.pdf
* Jonathan Chappelon, María Pastora Revuelta Marchena, and María Isabel Sanz Domínguez,
  *Modular Schur numbers*, Electronic Journal of Combinatorics 20(2) (2013), #P61,
  pp. 1–26, Theorem 1.2 (p. 3), the original source of the formula.
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p61
-/

namespace MetaMathlibExt

/-- **Modular Schur numbers modulo 3.** Let $k$ and $l$ be positive integers and let $S_3(k, l)$
be the generalized Schur number modulo $3$. If $l \equiv 1 \pmod 3$, then $S_3(k, l) = 0$.
Otherwise $S_3(1, l) = 1$, and $S_3(k, l) = 2$ for every $k \ge 2$.

The paper quotes this result from Chappelon, Revuelta Marchena, and Sanz Domínguez,
*Modular Schur numbers* (2013).

Source: Jourdan D'orville, Kai An Sim, Kok Bin Wong, and Chee Kit Ho, *Modular
Generalizations of Schur Numbers*, INTEGERS 25 (2025), Article A62, Theorem 2
(`integers-2025-A62-thm-2`). -/
public theorem modularSchurNumber_three (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (l ≡ 1 [MOD 3] → modularSchurNumber 3 k l = 0) ∧
      (¬ l ≡ 1 [MOD 3] →
        (k = 1 → modularSchurNumber 3 k l = 1) ∧ (2 ≤ k → modularSchurNumber 3 k l = 2)) := by
  refine ⟨(modularSchurNumber_eq_zero_iff 3 k l (by decide) hk hl).mpr, ?_⟩
  intro hmod
  have hl_ne : l ≠ 1 := by
    rintro rfl
    exact hmod (Nat.ModEq.refl 1)
  have hprime := modularSchurNumber_prime 3 l Nat.prime_three hl (by omega) hmod
  refine ⟨?_, hprime.2 k⟩
  rintro rfl
  exact hprime.1 1 (by decide) (by decide)

end MetaMathlibExt
