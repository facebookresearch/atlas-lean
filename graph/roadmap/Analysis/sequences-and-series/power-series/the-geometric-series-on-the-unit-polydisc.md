# The geometric series on the unit polydisc

Let $n\ge 1$ and let $z=(z_1,\ldots,z_n)$ lie in the unit polydisc, so that $|z_j|<1$ for each $j$. For $\alpha=(\alpha_1,\ldots,\alpha_n)$ a tuple of nonnegative integers, write $z^\alpha=\prod_{j=1}^n z_j^{\alpha_j}$. Then

$$\sum_{\alpha\in\mathbb N_0^n}z^\alpha=\prod_{j=1}^n\frac{1}{1-z_j}.$$

The coordinate exponents vary independently. The series of absolute values converges uniformly on each compact subset of the open polydisc, and the sum does not depend on how the multi-indices are enumerated.

## Depends on

- [Open unit disc](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md): each coordinate varies independently over this open disc.
- [Polyradius Weight](../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/polyradius-weight.md): the modulus of a monomial is the multi-index weight with radii $|z_j|$.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): use the ordinary topology of complex coordinate space.
- [Extended supremum norm on a set](../convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the tails of the absolute-value series must tend to zero uniformly on the chosen compact set.

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): the increasing open polydiscs $\max_j|z_j|<r$, $0<r<1$, cover the unit polydisc. One of them contains the whole compact set.
- [Sum separable](../../../Algebra/big-operators/separable-multiple-sums/sum-separable.md): factor each finite rectangular sum by coordinates by iterating the two-index identity. Every finite set of multi-indices lies in such a rectangle.
- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): each coordinate sum tends to $(1-z_j)^{-1}$. Using $r$ in all coordinates shows that the nonnegative majorant series with terms $r^{\alpha_1+\cdots+\alpha_n}$ has finite sum $(1-r)^{-n}$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): apply the uniform majorant test to the absolute values in any enumeration. The majorant controls all terms outside large index rectangles, so the factored rectangular limits give the same sum.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=20), v4.5 (December 9, 2026), §1.2, multi-index summation on p. 19 and the geometric series and compact convergence immediately before Theorem 1.2.1 on p. 20.
- Pinned Mathlib: [the one-variable geometric sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L474-L478) and [the product of two absolutely convergent sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/InfiniteSum.lean#L68-L74).
