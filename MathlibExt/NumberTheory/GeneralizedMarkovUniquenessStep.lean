/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

/-!
# Children and vertices of generalized Cohn trees

This module publicly re-exports `MetaMathlibExt.IsGenCohnTriple.step`, proved in
`MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree`: both children of
a generalized Cohn triple are Cohn triples over the corresponding Vieta jumps. It also shows
that, for natural $k$, integer $\ell$ and any finite path, the vertices of the narrow Cohn and
Markov trees at that path are associated.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Theorem 3.5 (p. 10),
  Corollary 3.9 (p. 13), and Corollary 3.15 (p. 16).
  https://math.colgate.edu/~integers/aa91/aa91.pdf#page=16
-/

namespace MetaMathlibExt

/-- **Vertices of the generalized Cohn tree are Cohn triples over the Markov tree.** For every
natural number $k$, every integer $\ell$ and every path $w$ (a finite sequence of left and
right steps), the vertex $(P, Q, R)$ of the $k$-generalized Cohn tree $\mathrm{GCT}(k, \ell)$
at $w$ is a $k$-generalized Cohn triple associated with the vertex $(a, b, c)$ of the
$k$-generalized Markov tree $\mathrm{MT}(k)$ at the same path $w$.

The source phrases this as the canonical graph isomorphism
$\mathrm{GCT}(k, \ell) \to \mathrm{MT}(k)$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.15. -/
public theorem genCohnTree_isGenCohnTriple (k : ℕ) (ℓ : ℤ) (w : List Bool) :
    IsGenCohnTriple k (genCohnTree k ℓ w).1 (genCohnTree k ℓ w).2.1 (genCohnTree k ℓ w).2.2
      (genMarkovTree k w).1 (genMarkovTree k w).2.1 (genMarkovTree k w).2.2 := by
  rw [genCohnTree_eq_wideGenCohnTree, ← wideGenMarkovTree_cons k false w]
  exact (wideGenCohnTree_isGenCohnTriple k ℓ).1 (false :: w)

end MetaMathlibExt
