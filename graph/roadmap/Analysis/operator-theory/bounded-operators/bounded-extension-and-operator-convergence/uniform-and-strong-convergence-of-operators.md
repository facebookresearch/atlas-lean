# Uniform and strong convergence of bounded operators

Let $X$ and $Y$ be normed spaces over the same field $\mathbb{R}$ or $\mathbb{C}$, and let $\mathcal{B}(X, Y)$ be the space of bounded linear maps $X \to Y$ with the operator norm $\|\cdot\|$. Let $(T_n)$ be a sequence in $\mathcal{B}(X, Y)$ and let $T \in \mathcal{B}(X, Y)$.

- $T_n$ *converges uniformly* to $T$, or converges to $T$ in the operator norm topology, if $\|T_n - T\| \to 0$ as $n \to \infty$.
- $T_n$ *converges strongly* to $T$ if $T_n x \to T x$ in $Y$, that is, $\|T_n x - T x\| \to 0$, for every $x \in X$.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), Definition 5.39 (uniform convergence), §5.5, p. 109, and Definition 5.44 (strong convergence), §5.5, p. 111, in the [authors' chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf).
