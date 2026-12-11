# Garside super and ultra summit set attacks on braid CSP

Cycling and decycling in the Artin braid group $B_n$ conjugate any braid into its finite Super Summit Set by a finite sequence of operations, and the Ultra Summit Set characterizes conjugacy.

Let $B_n$ ($n \ge 3$) be the Artin braid group equipped with the Garside fundamental braid $\Delta_n$ and left-canonical normal form $x = \Delta_n^p A_1 \cdots A_k$ ($p = \inf(x) \in \mathbb{Z}$, $k = \ell(x) \ge 0$, $\sup(x) = p + k$). Define the *cycling* map $\mathbf{c}(x) = \Delta_n^p A_2 \cdots A_k (\tau^{-p}(A_1))$ and *decycling* map $\mathbf{d}(x) = \Delta_n^p (\tau^{p}(A_k)) A_1 \cdots A_{k-1}$ (where $\tau(z) = \Delta_n^{-1} z \Delta_n$), both conjugating $x$ without decreasing $\inf$ or increasing $\sup$.

**Theorem (Elrifai–Morton, 1994; Gebhardt, 2005).** For any braid $x \in B_n$, define its *Super Summit Set* $\mathrm{SSS}(x)$ as the set of conjugates of $x$ attaining minimal canonical length $\ell_{\min}(x)$, and its *Ultra Summit Set* $\mathrm{USS}(x) = \{ y \in \mathrm{SSS}(x) : \mathbf{c}^m(y) = y \text{ for some } m \ge 1 \}$. Then:

1. Both $\mathrm{SSS}(x)$ and $\mathrm{USS}(x)$ are finite, nonempty conjugacy invariants of $x$, and two braids $x, y \in B_n$ are conjugate if and only if $\mathrm{USS}(x) = \mathrm{USS}(y)$ (equivalently any $y' \in \mathrm{USS}(y)$ lies in $\mathrm{USS}(x)$).
2. Repeated cycling and decycling conjugates any input braid into $\mathrm{SSS}(x)$ by a finite sequence of operations. Iterating cycling from an element of $\mathrm{SSS}(x)$ reaches a periodic element in $\mathrm{USS}(x)$ in finitely many steps.
3. Every two elements $y', y'' \in \mathrm{USS}(x)$ are connected by a chain of *minimal simple conjugations* (computed via transport and pullback), so traversing the finite connected graph on $\mathrm{USS}(x)$ finds a conjugator $s \in B_n$ between any two conjugate braids $x, y \in B_n$ satisfying $s x s^{-1} = y$.

## Remarks

The source's claims beyond the statement above. Gebhardt (arXiv:math/0306199v2, 2003, §5): "With the exception of very small values of $r$ ($r = 2, 5$), the average size of $U_x$ is of the order of $2r$, in particular almost independent of $n$, for the case of presentation (1) from Section 1.1."

## Depends on

- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)
- [Garside's solution of the conjugacy problem in braid groups](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/conjugacy-problem-in-braid-groups/braid-conjugacy-problem-solvable-holds.md)
- [Conjugacy Search Problem in a finitely generated group](conjugacy-search-problem.md)

## Proof depends on

- [Braid group on n strands](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/endomorphisms-of-braid-groups/braid-group.md)
- [Garside's solution of the conjugacy problem in braid groups](../../../../GroupTheory/presentations-and-decision-problems/braid-and-artin/conjugacy-problem-in-braid-groups/braid-conjugacy-problem-solvable-holds.md)

## Sources

- E. A. Elrifai and H. R. Morton, "Algorithms for Positive Braids", *The Quarterly Journal of Mathematics* 45(4), 1994, Sections 2–4 ([DOI 10.1093/qmath/45.4.479](https://doi.org/10.1093/qmath/45.4.479)).
- V. Gebhardt, "A new approach to the conjugacy problem in Garside groups", *Journal of Algebra* 292(1), 2005, Theorem 1.12 and Section 5 ([DOI 10.1016/j.jalgebra.2005.02.002](https://doi.org/10.1016/j.jalgebra.2005.02.002); [arXiv:math/0306199v2](https://arxiv.org/abs/math/0306199v2)).
