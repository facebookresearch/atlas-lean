# For a bounded linear operator $A$ on a Banach space, the family $(e^{tA})_{t\in\mathbb{R}}$ is a one-parameter uniformly continuous group

Let $X$ be a Banach space over $\mathbb{R}$ or $\mathbb{C}$, that is, a normed space that is complete for the metric $d(x, y) = \|x - y\|$, and let $\mathcal{B}(X)$ be the Banach space of bounded linear operators $X \to X$ with the operator norm. For $B \in \mathcal{B}(X)$, the exponential

$$e^{B} = \sum_{n = 0}^{\infty} \frac{1}{n!} B^n = I + B + \frac{1}{2!} B^2 + \frac{1}{3!} B^3 + \cdots$$

is the sum of this series in $\mathcal{B}(X)$, which converges absolutely in the operator norm because $\sum_n \|B\|^n / n! = e^{\|B\|}$ is finite; here $B^0 = I$ is the identity operator.

Let $A \in \mathcal{B}(X)$ and put $T(t) = e^{tA}$ for $t \in \mathbb{R}$. Then:

1. $T(0) = I$;
2. $T(s)\,T(t) = T(s + t)$ for all $s, t \in \mathbb{R}$;
3. $T(t) \to I$ uniformly as $t \to 0$: $\|T(t) - I\| \to 0$.

A family $\{T(t) : t \in \mathbb{R}\}$ of bounded linear operators with these three properties is called a one-parameter uniformly continuous group.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [The bounded operators into a Banach space form a Banach space](bounded-operators-into-a-banach-space-form-a-banach-space.md): the series defining $e^{B}$ converges in $\mathcal{B}(X)$.
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md): completeness for the distance induced by the norm.
- [Uniform convergence of bounded operators](uniform-convergence-of-operators.md): the operator norm topology.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [The operator norm is submultiplicative](../operator-norm-submultiplicative.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the scalar series at $\|B\|$ bounds the sum of the operator norms of the terms.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§5.5, (5.17) and the ensuing convergence comparison, p. 112; Theorem 5.49 and the definition following it, p. 113](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=23). The text gives the exponential series and its absolute convergence. The theorem states the three group properties and their proof is posed as an exercise in the same passage.

## Related topics

- [The generator of an exponential semigroup](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)
