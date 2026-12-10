# Poisson generating function of a sequence

For a complex sequence $(a_k)_{k\ge0}$, suppose that $\sum_{k\ge0}a_k z^k/k!$ converges to $s$ in increasing index order. The Poisson generating function is defined at each such $z\in\mathbb C$ by $\alpha(z)=e^{-z}s$.

## Remarks

Flajolet and Sedgewick (§VIII.5.3, p. 572, before Eq. (60)) give a probabilistic interpretation. At a nonnegative real $\lambda$ where the series converges absolutely, $\alpha(\lambda)$ is the mean of the sequence under the Poisson law of parameter $\lambda$. The [mass at index $k$](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md) is $e^{-\lambda}\lambda^k/k!$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.3, definition and interpretation immediately preceding Eq. (60), p. 572](https://ac.cs.princeton.edu/home/AC.pdf).
