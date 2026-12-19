# Signed Cauchy integral on a product of annuli

Let $n\ge1$ be an integer, $c\in\mathbb C^n$ and $a,b\in(0,\infty)^n$. Set

$$
D=\{z\in\mathbb C^n:a_j<|z_j-c_j|<b_j\text{ for every }1\le j\le n\}.
$$

Let $U\subseteq\mathbb C^n$ be open with $\overline D\subseteq U$ and let $f:U\to\mathbb C$ be holomorphic. For $J\subseteq\{1,\ldots,n\}$ let $T_J$ be the product of the circles centered at $c_j$ with radius $a_j$ for $j\in J$ and $b_j$ otherwise. Each circle is traversed once counterclockwise. For every $w\in D$,

$$
f(w)=\frac{1}{(2\pi i)^n}\sum_{J\subseteq\{1,\ldots,n\}}(-1)^{|J|}
\int_{T_J}\frac{f(z)}{\prod_{j=1}^n(z_j-w_j)}\,dz_1\cdots dz_n.
$$

The product integral means successive circle integrals, with coordinate $1$ outermost. If $a_j\ge b_j$ for some $j$, there is no $w\in D$ and no evaluation is asserted.

## Depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): use complex differentiability on the open set.
- [Cauchy-type integral of a continuous density](../../../../../Analysis/complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md)
- [Piecewise smooth circle paths](../../../../../Analysis/complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): restrict the function to a coordinate line.
- [The divided differences of a holomorphic function are holomorphic](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): use the first divided difference at the evaluation point.
- [Cauchy–Goursat on an annulus with continuous boundary values](annular-cauchy-goursat-with-boundary-continuity.md): apply to the regular divided difference, not to the integrand with a pole.
- [Circle integrals of functions with simple poles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): apply only to the reciprocal kernel, with one pole in the outer disc and none in the inner disc.
- [Taking one coordinate outside a torus integral](one-coordinate-of-a-torus-integral.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, [*Analytic Combinatorics in Several Variables*](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=479), expanded second edition, Cambridge University Press (2024), authors’ PDF, Appendix A, §A.4, pp. 478–479, torus and polyannulus definitions, Proposition A.29, equation (A.4.3) and its proof, with the induction in Proposition A.28.
- Pinned Mathlib: [one-dimensional torus integral as a circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/TorusIntegral.lean#L199-L210) for the integral convention.
