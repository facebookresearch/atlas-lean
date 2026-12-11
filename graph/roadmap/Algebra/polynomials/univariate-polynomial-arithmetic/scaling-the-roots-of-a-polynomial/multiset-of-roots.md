# The multiset of roots after scaling by a unit

Let $R$ be a commutative integral domain and let $s$ be a unit in $R$. For each polynomial $p\in R[X]$, form the multiset of its roots **in $R$**, counted with multiplicity, with the empty multiset assigned to the zero polynomial. The multiset for $S_s(p)$ is obtained from the multiset for $p$ by replacing each entry $a$ by $sa$.

No splitting hypothesis on $p$ is needed. Roots that would only exist after a field extension are not entries of either multiset.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for the root list of a monic complex polynomial and a nonzero complex scale. The pinned result is about roots in the given domain for a unit scale; it does not require an algebraic closure.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.roots_scaleRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L355 "Polynomial.roots_scaleRoots").
