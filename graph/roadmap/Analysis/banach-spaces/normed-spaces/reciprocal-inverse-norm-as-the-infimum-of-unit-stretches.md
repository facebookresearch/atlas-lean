# The reciprocal inverse norm is the infimum of the stretches of unit vectors

Let $X$ be a nonzero complex Banach space, and let $A:X\to X$ be a bounded linear bijection. Then

$$\inf_{\|x\|=1}\|Ax\|=\frac{1}{\|A^{-1}\|}.$$

The infimum is a lower bound valid for every unit vector; the formula does not assert that a unit vector realizes it.

## Depends on

- [Normed vector space](normed-space.md): the norms of the input and output vectors are taken in the same space.
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md): a Banach space is complete for its norm metric.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the inverse norm is the supremum of the image norms on the closed unit ball.

## Proof depends on

- [Bounded inverse theorem](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md): the inverse $B=A^{-1}$ is bounded, and $K=\|B\|>0$ because $X$ is nonzero and $B$ is a bijection. Since $\|x\|=\|BAx\|\le K\|Ax\|$, every unit vector satisfies $\|Ax\|\ge K^{-1}$.
- [The operator norm is approached on the open unit ball](operator-norm-is-approached-on-the-open-unit-ball.md): for $0<r<K$ choose $y$ with $\|y\|<1$ and $\|By\|>r$. Then $x=By/\|By\|$ is a unit vector and $\|Ax\|=\|y\|/\|By\|<1/r$. Taking $r\uparrow K$ gives the reverse inequality without assuming that $B$ attains its norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=42), AMS Graduate Studies in Mathematics 157 (2014), §0.5. The inverse-norm identity is posed as an exercise in Problem 0.31, printed p. 30, with the operator norm in (0.60)–(0.61), p. 27, and the bounded endomorphism algebra on p. 29.
