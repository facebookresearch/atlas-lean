# The bounded operators into a Banach space form a Banach space

Let $X$ be a normed space and $Y$ a Banach space, that is, a normed space that is complete for the metric $d(y, y') = \|y - y'\|$, both over the same field $\mathbb{R}$ or $\mathbb{C}$. Let $\mathcal{B}(X, Y)$ be the vector space of bounded linear maps $X \to Y$, with the pointwise operations $(S + T)x = Sx + Tx$ and $(\lambda T)x = \lambda\,Tx$, and with the operator norm $\|T\|$.

Then $\mathcal{B}(X, Y)$ is a Banach space for the operator norm: every sequence $(T_n)$ in $\mathcal{B}(X, Y)$ with $\|T_n - T_m\| \to 0$ as $n, m \to \infty$ has a limit $T \in \mathcal{B}(X, Y)$ with $\|T_n - T\| \to 0$.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): completeness for the distance induced by the norm.
- [Uniform and strong convergence of bounded operators](uniform-and-strong-convergence-of-operators.md): the operator norm topology.

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), Theorem 5.41, §5.5, p. 110, with the vector-space structure and operator norm of $\mathcal{B}(X, Y)$ described at the start of §5.5, p. 108, and the definition of a Banach space, Definition 5.1, §5.1, p. 91, in the [authors' chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf).
