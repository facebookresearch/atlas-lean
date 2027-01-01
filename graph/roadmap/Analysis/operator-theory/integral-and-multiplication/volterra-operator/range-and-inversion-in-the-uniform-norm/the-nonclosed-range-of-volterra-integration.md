# The nonclosed range of Volterra integration

For the operator $(Vf)(x)=\int_0^x f(t)\,dt$ on $X=C([0,1],\mathbb R)$, its range, the set of all $Vf$ with $f\in X$, is

$$
\{F\in C^1([0,1],\mathbb R):F(0)=0\}.
$$

Here the derivative is one-sided at the ends. This subspace is not closed in $X$ with the supremum norm.

## Depends on

- [The Volterra operator](../volterra-operator.md)
- [The domain of the Volterra operator](../volterra-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Volterra integrals vanish at the left endpoint](../volterra-operator-apply-zero.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [The clamped extension is continuous](../volterra-extend-continuous.md)
- [The clamped extension agrees with the original function on the unit interval](../volterra-extend-apply-of-mem.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [The Volterra operator has norm at most one](../norm-volterra-operator-le-one.md)
- [Cosine inputs preclude a lower norm bound](cosine-inputs-preclude-a-lower-norm-bound.md)
- [A lower norm bound for injective maps with closed range](a-lower-norm-bound-for-injective-maps-with-closed-range.md), applied to $V$: it is injective because the derivative of $Vf$ is $f$, and the cosine inputs rule out the bound that a closed range would give.
- [Bounded inverse theorem](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), World Scientific, §5.3, Example 5.28, p. 104, after (5.11); Proposition 5.30 and Example 5.31, p. 105, for the closed-range test.
