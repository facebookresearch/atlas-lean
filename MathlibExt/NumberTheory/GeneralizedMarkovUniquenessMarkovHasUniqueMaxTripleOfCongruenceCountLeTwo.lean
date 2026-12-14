/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo

/-!
# Uniqueness criterion for classical Markov numbers

A classical Markov number different from `1` and `2` is the maximum of a unique Markov
triple up to order when its congruence has at most two solutions. This follows by
specializing the generalized congruence criterion to parameter `0`.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.2 (citing Aigner,
Corollary 3.17).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Uniqueness criterion for classical Markov numbers.** Let $b \ne 1, 2$ be a Markov number
(a $0$-generalized Markov number). If the congruence $x^2 + 1 \equiv 0 \pmod{b}$ has at most
two solutions $x$ with $0 \le x < b$, then $b$ is the maximum of a unique Markov triple up to
order.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.2 (citing Aigner,
Corollary 3.17). -/
public theorem markov_hasUniqueMaxTriple_of_congruenceCount_le_two {b : ℕ}
    (hb : IsGenMarkovNumber 0 b) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hcount : genMarkovCongruenceCount 0 b ≤ 2) : HasUniqueMaxGenMarkovTriple 0 b
    := by
  exact hasUniqueMaxGenMarkovTriple_of_congruenceCount_le_two hb hb1 hb2 hcount

end

end MetaMathlibExt
