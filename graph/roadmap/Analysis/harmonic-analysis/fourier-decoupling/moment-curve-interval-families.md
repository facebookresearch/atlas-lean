# Interval families for multiscale moment-curve decoupling

Let $n\ge 2$ be an integer, put $M_n=n!$, and fix an integer $K\ge 2M_n$.
In the parameter domain $[0,1]$ of the [moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md),
choose $M_n$ intervals

$$
I_i=\left[\frac{a_i}{K},\frac{a_i+1}{K}\right],\qquad 1\le i\le M_n,
$$

where $a_i\in\{0,\ldots,K-1\}$ and $|a_i-a_j|\ge 2$ whenever $i\ne j$.

For $0<\delta\le 1$ and real $q$ with $\delta^q\le 1/K$, the remaining data
are the families $\mathcal J_{i,q}$ indexing the sums over subintervals of
$I_i$ of length $\delta^q$. Use either of the following conventions:

- **Equal subdivision.** When $N=1/(K\delta^q)$ is a positive integer,
  take the $N$ consecutive closed intervals of length $\delta^q$ starting
  at the left endpoint of $I_i$, with successive intervals sharing an endpoint.
- **Cover.** Supply a finitely overlapping cover of each $I_i$ by intervals
  $J\subseteq I_i$ of length $\delta^q$. Each point of $I_i$ must belong to
  at least one and at most a fixed finite number of members of $\mathcal J_{i,q}$.
  In particular, for nonintegral $1/(K\delta^q)$ this option takes a cover
  as input rather than prescribing a subdivision.

## Depends on

- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, [*Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n2-p07-p.pdf), Ann. of Math. 184(2) (2016), 633–682, §1, p. 635, (2) and the interval-sum conventions after Theorem 1.2; §6, Lemma 6.3, p. 641 ($M_n$); §8, p. 656, choice of $I_i$ and indices in the display defining $D_t$.
