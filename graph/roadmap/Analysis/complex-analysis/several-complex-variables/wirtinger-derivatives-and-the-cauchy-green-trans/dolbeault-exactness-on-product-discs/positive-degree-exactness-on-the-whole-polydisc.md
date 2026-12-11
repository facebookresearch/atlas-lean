# Global vanishing in positive barred degree on a possibly unbounded polydisc

On a possibly unbounded polydisc $\Delta\subseteq\mathbb C^n$, let $\eta$ be a smooth $(p,q)$-form with $0\le p\le n$, $1\le q\le n$, and $\bar\partial\eta=0$. Then a smooth $(p,q-1)$-form $\omega$ exists on **all** of $\Delta$ with $\bar\partial\omega=\eta$. Equivalently $H^{p,q}_{\bar\partial}(\Delta)=0$ in those degrees. There is no support restriction on the data or on the primitive.

## Depends on

- [A polydisc with permitted whole-plane factors](possibly-unbounded-polydisc.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A closed form of positive barred degree is exact on a smaller polydisc](closed-forms-on-a-smaller-polydisc.md): exhaust the product by bounded nested polydiscs. For $q>1$, the difference of two local primitives has positive barred degree and is closed, so solve for its primitive on a smaller polydisc.
- [Existence of smooth partitions of unity](../../../../../Geometry/differential-geometry/differentiable-manifolds/partition-of-unity-existence.md): multiply that correction by a smooth cutoff equal to one on the innermost polydisc before taking its barred derivative. The corrected primitives then agree on the previous inner polydisc.
- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for $q=1$ the local differences have holomorphic coefficients; subtract Taylor polynomials leaving errors at most $2^{-k}$ on the inner polydiscs. The estimates sum to a uniform Cauchy bound there.
- [Weierstrass convergence theorem in several variables](../../locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): on each polydisc the difference between the resulting limit and a fixed smooth primitive is holomorphic coefficientwise. This proves smoothness and the required differential identity without differentiating an arbitrary uniform limit.

## Expansion

Attach the compact-uniform Taylor approximation of holomorphic coefficient differences on the nested polydiscs in the degree-one part of the proof of Theorem 4.4.5, pp. 144–145.

## Related topics

- [The `∂̄`-Poincaré lemma on polydiscs](../../exists-cont-diff-on-bar-deriv-along-sing.md): shrinking to a smaller bounded polydisc in bidegree (0,1) does not give full-domain solvability for all positive barred degrees.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.4, Theorem 4.4.5, p. 141, proof on pp. 144–145 and Figure 4.5. The ball and punctured-factor extensions are separate exercises.
