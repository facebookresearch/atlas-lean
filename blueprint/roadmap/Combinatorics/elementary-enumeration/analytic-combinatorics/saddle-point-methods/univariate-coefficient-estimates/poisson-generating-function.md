# Poisson generating function of a sequence

For a complex sequence $(a_k)_{k\ge0}$ (including real sequences), its Poisson generating function on the domain of convergence of its exponential series is $\alpha(z)=e^{-z}\sum_{k\ge0}a_kz^k/k!$. At a nonnegative real $\lambda$ in this domain where the series converges absolutely, $\alpha(\lambda)$ is the Poisson-weighted average of the $a_k$, with weight $e^{-\lambda}\lambda^k/k!$ at $k$.

## Expansion

Statement prerequisites:

- [Poisson law as a probability measure](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.3, definition and interpretation immediately preceding Eq. (60), p. 572](https://ac.cs.princeton.edu/home/AC.pdf).
