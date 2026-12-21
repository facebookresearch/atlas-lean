# Which finite difference operators preserve a root gap of at least one?

For a nonzero real-rooted polynomial $p\in\mathbb R[x]$ of degree at least two, its **mesh** is the least distance between consecutive roots in increasing order, counting multiplicities. A repeated root gives mesh $0$. In degrees zero and one the mesh is $+\infty$.

Let $k\ge 0$ be an integer and let $a_0,\ldots,a_k$ be real constants with $a_k\ne 0$. Define a finite difference operator $T$ and its symbol $Q$ by

$$
T(p)(x)=\sum_{j=0}^{k}a_jp(x-j),\qquad Q(t)=\sum_{j=0}^{k}a_jt^j.
$$

The following are equivalent:

1. For every nonzero real-rooted $p$ of mesh at least $1$, the output $T(p)$ is either zero or real-rooted of mesh at least $1$.
2. Every complex zero of $Q$ is real and nonnegative.

There is no sign restriction on the roots of the input $p$.

## Depends on

- [Real-rooted polynomials](../../../zeros-of-polynomials/real-rooted-polynomials/is-real-rooted.md), applied to the complex roots of a real polynomial.
- Brändén–Krasikov–Shapiro, §1, pp. 1–2 of the cited manuscript: the mesh convention and Definition 1 of a discrete hyperbolicity preserver.

## Proof depends on

- Brändén–Krasikov–Shapiro, §1, Theorem 2, p. 2, and §2, p. 6: the first-order shift result for each positive symbol root, together with translations for zero roots, gives the sufficiency direction by composition.
- [Generalized falling factorial](../../../../Combinatorics/stirling-bell-eulerian/generalized-stirling-numbers/hsu-shiue-generalized-stirling-numbers/generalized-falling-factorial.md), with unit increment, for the test polynomials in the necessity proof (§2, p. 6).
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md), for persistence of zeros near an isolated root of the limit polynomial. The authors use Hurwitz's theorem on continuity of zeros with equation (5) in §2, p. 6, to obtain real-rootedness of the symbol and to exclude a negative symbol root using the mesh condition.

## Expansion

Separate the mesh convention from the operator on real polynomials. Express preservation with zero output allowed, and the symbol condition with quantification over complex roots.

## Sources

- Petter Brändén, Ilia Krasikov and Boris Shapiro, [*Elements of Pólya-Schur theory in the finite difference setting*](https://doi.org/10.1090/proc/13115), *Proceedings of the American Mathematical Society* **144** (2016), no. 11, 4831–4843. Locators refer to [arXiv:1204.2963v2](https://arxiv.org/abs/1204.2963v2): mesh, §1, p. 1; Definition 1 and Theorem 2, p. 2; Theorem 3 and equation (2), p. 3; proof in §2, p. 6.
