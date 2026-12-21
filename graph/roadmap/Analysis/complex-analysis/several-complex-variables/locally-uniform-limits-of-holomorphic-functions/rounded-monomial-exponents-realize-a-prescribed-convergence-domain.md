# Rounded monomial exponents realize a prescribed convergence domain

Choose nonnegative real weights $\alpha_1,\ldots,\alpha_n$ and a real number $\beta$. For each integer $k\ge0$ write $m_j(k)=\lceil k\alpha_j\rceil$, the least integer not below $k\alpha_j$. The convergence domain of the series of complex monomials

$$\sum_{k=0}^{\infty}e^{-k\beta}\prod_{j=1}^{n}z_j^{m_j(k)}$$

is exactly the open set

$$\left\{z\in\mathbb C^n:\prod_{j=1}^{n}|z_j|^{\alpha_j}<e^\beta\right\}.$$

Here the convergence domain means the interior of the absolute-convergence set, and $0^0=1$. A coordinate of weight zero imposes no restriction.

## Depends on

- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the weights in the inequality are real; the powers in the monomials are nonnegative integers.
- [Convergence of a series in order](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): absolute convergence means that the partial sums of the real moduli of the displayed terms have a finite limit.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): take the interior in the ordinary topology of complex coordinate space.

## Proof depends on

- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): write $T(z)=e^{-\beta}\prod_{\alpha_j>0}|z_j|^{\alpha_j}$. At a point with $T(z)<1$, choose positive radii $r_j>|z_j|$ sufficiently close that $t=e^{-\beta}\prod_{\alpha_j>0}r_j^{\alpha_j}<1$. Since $0\le m_j(k)-k\alpha_j<1$, on the closed polydisc $|w_j|\le r_j$ each term in modulus is at most $t^k\prod_{\alpha_j>0}\max(1,r_j)$. The geometric majorant is summable even when the original point has a zero coordinate of positive weight.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the same majorant on this whole polydisc gives absolute convergence throughout a neighborhood of the point.
- [Terms of a convergent series tend to zero](../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): if $T(z)\ge1$, all positive-weight coordinates are nonzero. The modulus of the $k$-th term is at least $T(z)^k\prod_{\alpha_j>0}\min(1,|z_j|)$, since each rounding error is less than one. This positive lower bound rules out absolute convergence, including at equality. When all weights vanish the products are empty and the series itself is the geometric series with ratio $e^{-\beta}$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=102), v4.5 (December 9, 2026), §2.6. This construction is posed as an exercise in Exercise 2.6.19, p. 102, in the sequence of exercises leading to Proposition 2.6.4, p. 103. The hint compares the rounded exponents with the original weights. For the definition of the convergence domain see §1.2, p. 23.
