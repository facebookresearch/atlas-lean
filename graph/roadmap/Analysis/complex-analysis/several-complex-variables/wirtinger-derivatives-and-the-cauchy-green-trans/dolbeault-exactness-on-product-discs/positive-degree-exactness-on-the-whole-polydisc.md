# Global vanishing in positive barred degree on a possibly unbounded polydisc

On a possibly unbounded polydisc $\Delta\subseteq\mathbb C^n$, let $\eta$ be a smooth $(p,q)$-form with integers $p\ge0$, $q\ge1$, and $\bar\partial\eta=0$. Then a smooth $(p,q-1)$-form $\omega$ exists on **all** of $\Delta$ with $\bar\partial\omega=\eta$. Equivalently $H^{p,q}_{\bar\partial}(\Delta)=0$ for $q\ge1$. There is no support restriction on the data or on the primitive.

## Depends on

- [A polydisc with permitted whole-plane factors](possibly-unbounded-polydisc.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A closed form of positive barred degree is exact on a smaller polydisc](closed-forms-on-a-smaller-polydisc.md): exhaust the product by bounded nested polydiscs. For $q>1$, the difference of two local primitives has positive barred degree and is closed, so solve for its primitive on a smaller polydisc.
- [Existence of smooth partitions of unity](../../../../../Geometry/differential-geometry/differentiable-manifolds/partition-of-unity-existence.md): multiply that correction by a smooth cutoff equal to one on the innermost polydisc before taking its barred derivative. The corrected primitives then agree on the previous inner polydisc.
- [Cauchy estimates on a polydisc, along complex lines](../../holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le-of-po.md), [Iterated Deriv comp line](../../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md), and [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): on a strictly smaller concentric closed polydisc, the Taylor polynomials of each holomorphic difference converge uniformly. Apply the disc expansion along the complex lines through the center; the diagonal coefficient bounds give a common geometric tail.
- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): in the scalar $p=0,q=1$ step the local differences are holomorphic; subtract Taylor polynomials leaving errors at most $2^{-k}$ on the inner polydiscs. The estimates sum to a uniform Cauchy bound there.
- [Weierstrass convergence theorem in several variables](../../locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): on each polydisc the difference between the resulting limit and a fixed smooth primitive is holomorphic coefficientwise. This proves smoothness and the required differential identity without differentiating an arbitrary uniform limit.

## Expansion

Attach the reduction of the $q=1$ case from general $p$ to $p=0$ in Exercise 4.4.6, p. 139, explicitly invoked in the proof of Theorem 4.4.5 on p. 144.

## Related topics

- [The `∂̄`-Poincaré lemma on polydiscs](../../exists-cont-diff-on-bar-deriv-along-sing.md): shrinking to a smaller bounded polydisc in bidegree (0,1) does not give full-domain solvability for all positive barred degrees.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.4, Theorem 4.4.5, p. 141, proof on pp. 144–145 and Figure 4.5. The ball and punctured-factor extensions are separate exercises. For approximation on compact subpolydiscs see Theorem 1.2.1, pp. 20–21, applied on an intermediate polydisc with closure inside the domain of the difference.
