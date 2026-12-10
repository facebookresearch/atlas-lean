# Poisson generating function of a sequence

For a complex sequence $(a_k)_{k\ge0}$, suppose that $\sum_{k\ge0}a_k z^k/k!$ converges to $s$ in increasing index order. The Poisson generating function is defined at each such $z\in\mathbb C$ by $\alpha(z)=e^{-z}s$.

## Remarks

The source's claims beyond the statement above. Flajolet and Sedgewick (§VIII.5.3, p. 572, before Eq. (60)) note, in paraphrase, that the Poisson generating function is a simple variant of the exponential generating function, obtained by multiplying it by $e^{-z}$, and that when $z$ takes a nonnegative real value $\lambda$ it can be viewed as a sum of the $a_k$ weighted by the Poisson probabilities $e^{-\lambda}\lambda^k/k!$ (see [Point probabilities of the Poisson law](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md)).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.3, definition and interpretation immediately preceding Eq. (60), p. 572](https://ac.cs.princeton.edu/home/AC.pdf).
