# Subring containing the identity

Let $R$ be a ring with identity. A *subring* of $R$ is a subset $S \subseteq R$ that contains $1$ and is closed under addition, multiplication and negation. It contains $0 = 1 + (-1)$, and it is a ring with identity under the operations of $R$, with the same identity element as $R$. Mathlib states this for rings with identity whose multiplication need not be associative: a subring is a subset containing $0$ and $1$ and closed under addition, multiplication and negation. With this convention the subset $\{0, 3\}$ of $\mathbb{Z}/6\mathbb{Z}$, which is closed under the operations and is a ring with identity element $3$, is not a subring, and the image of a ring homomorphism is a subring of its target. Subsets closed under the operations but not required to contain $1$ are on [Subrings not required to contain 1](subring.md).

## Sources

- Keith Conrad, *Standard definitions for rings*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/ringdefs.pdf, Definition 2.1, Example 2.3 and Theorem 3.5.
- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 1.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for subrings of a ring with identity as subsets that are both subsemirings, containing $0$ and $1$ and closed under addition and multiplication, and additive subgroups: [Subring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Subring/Defs.lean#L165 "Subring").
