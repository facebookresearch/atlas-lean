# A mixed power series complexifies on the product of its polydiscs

Let $a\in\mathbb C^n$ and let $P=\{z:|z_j-a_j|<r_j\text{ for all }j\}$, where each $r_j>0$. Suppose that a real-analytic function $f:P\to\mathbb C$ is given throughout $P$ by an absolutely convergent expansion

$$f(z)=\sum_{\alpha,\beta}c_{\alpha,\beta}(z-a)^\alpha(\bar z-\bar a)^\beta.$$

Here $\alpha$ and $\beta$ range over $n$-tuples of nonnegative integers, and powers denote products of coordinate powers. Write $P^*=\{\zeta:|\zeta_j-\bar a_j|<r_j\text{ for all }j\}$. The *same coefficients* give an absolutely convergent series in two independent complex variables $z\in P$ and $\zeta\in P^*$:

$$F(z,\zeta)=\sum_{\alpha,\beta}c_{\alpha,\beta}(z-a)^\alpha(\zeta-\bar a)^\beta.$$

Its sum is holomorphic on $P\times P^*$ and satisfies $F(z,\bar z)=f(z)$ for every $z\in P$.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): apply real analyticity to the real and imaginary parts in the underlying real coordinates; the hypothesis specifies one expansion on the entire given polydisc.
- [A polydisc with permitted whole-plane factors](../wirtinger-derivatives-and-the-cauchy-green-trans/dolbeault-exactness-on-product-discs/possibly-unbounded-polydisc.md): $P=\Delta_r(a)$ and $P^*=\Delta_r(\bar a)$ with the same finite polyradius.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each coordinate disc uses the complex modulus.
- [Polyradius Weight](../rings-of-convergent-power-series/polyradius-weight.md): the absolute value of a monomial is a product of coordinate radii raised to the multi-index powers.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): the two coordinates range independently in the doubled space.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy of $F$ means complex Fréchet differentiability in all $2n$ coordinates jointly at each point of $P\times P^*$.

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): choose $s_j<r_j$ above both coordinate distances $|z_j-a_j|$ and $|\zeta_j-\bar a_j|$. At the diagonal point determined by $w=a+(s_1,\ldots,s_n)$ the sum of $|c_{\alpha,\beta}|s^{\alpha+\beta}$ is finite. This bounds the terms uniformly in a neighborhood of $(z,\zeta)$.
- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): the partial sums are holomorphic polynomials in the independent coordinates.
- [Analytic On Nhd of tendsto Locally Uniformly On](../locally-uniform-limits-of-holomorphic-functions/analytic-on-nhd-of-tendsto-locally-unifo.md): their locally uniform limit is holomorphic. Substitution of $\zeta=\bar z$ recovers the given expansion term by term.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=107), v4.5 (December 9, 2026), §3.1, the independent-variable series and its product-polydisc convergence immediately before Proposition 3.1.5, printed p. 107, and the holomorphic complexification in that proposition.
