# A derivative vanishing on the zero set with a nonzero first partial there

Let $U\subseteq\mathbb C^n$ be a domain and $f:U\to\mathbb C$ holomorphic and not identically zero. Suppose $N=\{z\in U:f(z)=0\}$ is nonempty. Among the mixed holomorphic coordinate derivatives of $f$, let $k$ be the least total order for which some derivative is nonzero somewhere on $N$. Such an order exists, and $k\ge1$.

There are a derivative $h$ of $f$ of order $k-1$, a coordinate $j$, and a point $p\in N$ such that

$$h|_N=0,\qquad \frac{\partial h}{\partial z_j}(p)\ne0.$$

When $k=1$ one takes $h=f$. Here $h$ vanishes on the whole zero set, but the nonzero partial is asserted only at the selected point. This does not yet identify the zero sets of $h$ and $f$ near $p$.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the domain is open and connected; vanishing on an open neighborhood would force the original function to vanish throughout it.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic differentiation is over the complex numbers.
- [Exponent Of](../rings-of-convergent-power-series/exponent-of.md): the total order of a coordinate derivative is the length of its tuple of coordinate directions; its multi-index counts their occurrences.

## Proof depends on

- [Analytic At of differentiable On of mem nhds](../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): the holomorphic function is analytic near each point of the open set.
- [Taylor Coeff](../rings-of-convergent-power-series/taylor-coeff.md): translate a point of the zero set to the origin. If every mixed coordinate derivative there vanished, every Taylor coefficient would vanish, since each coefficient is a finite sum of normalized iterated coordinate derivatives.
- [Eventually Eq zero of taylor Coeff eq zero](../rings-of-convergent-power-series/eventually-eq-zero-of-taylor-coeff-eq-ze.md): vanishing of all those coefficients would make the function zero on a neighborhood.
- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): every such neighborhood contains a point where the function is nonzero. In particular at least one derivative has a nonzero value on the nonempty zero set.
- [Every nonempty set of natural numbers has a least element](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md): take the least order $k$ with this property. Order zero is excluded because $f|_N=0$. Pick a witnessing derivative and a point $p$ where it is nonzero. Drop its last differentiation, in coordinate $j$, to obtain $h$. Minimality says $h$ vanishes everywhere on $N$.
- [Holomorphic functions of several variables are smooth](cont-diff-on-infty-of-differentiable-on.md): successive holomorphic coordinate derivatives remain holomorphic; the selected first partial of the predecessor is the witnessing derivative.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=42), v4.5 (December 9, 2026), §1.6, proof of Theorem 1.6.2, printed p. 42, from the least-order choice of a derivative through the choice of a point with a nonzero partial. The implicit-function and slice arguments that follow are separate steps.
