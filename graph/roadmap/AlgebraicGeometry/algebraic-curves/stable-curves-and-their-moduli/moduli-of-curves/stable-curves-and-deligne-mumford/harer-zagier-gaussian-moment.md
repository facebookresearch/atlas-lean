# The Harer–Zagier polynomial as a Gaussian matrix moment

For an integer $m\ge 1$, let $c_g(m)$ count linear chord diagrams of genus $g$
with $m$ chords. These pair the numbered sides of an oriented $2m$-gon,
identifying paired sides in opposite directions. For a pairing $\tau$ and
the cyclic successor $\gamma$ on the sides, the permutation $\gamma\circ\tau$
has $m+1-2g$ cycles, including fixed points. There is **no** lower bound on
cycle length beyond one. Set $c_0(0)=1$ for the empty diagram and define

$$
P_m(u)=\sum_{g=0}^{\lfloor m/2\rfloor} c_g(m)\,u^{m+1-2g}
\qquad(m\ge 0).
$$

Let $N\ge 1$ be an integer. On the real vector space $\mathcal H_N$ of complex
Hermitian $N\times N$ matrices, let $\mu_N$ be the probability measure with
density proportional to $\exp(-\operatorname{Tr}(X^2)/2)$ relative to Lebesgue
measure. Thus $X$ has the law of $\sqrt N$ times a normalized Gaussian unitary
ensemble matrix. With the ordinary, unnormalized trace, for every $m\ge 0$,

$$
\int_{\mathcal H_N}\operatorname{Tr}(X^{2m})\,d\mu_N(X)
=P_m(N)
=\frac{(2m-1)!!}{2}\,[z^{m+1}]\left(\frac{1+z}{1-z}\right)^N.
$$

The brackets take a formal power series coefficient at zero, and
$(2m-1)!!=\prod_{j=1}^{m}(2j-1)$, with empty product one. In particular the
zeroth moment is $P_0(N)=N$.

## Depends on

- [Linear chord diagrams counted by genus](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/chord-count.md)
- [Boundary permutation of a chord diagram](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/boundary-perm.md)
- [Normalized Gaussian unitary ensemble and its eigenvalue density](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Identification of chord counts with pairing counts by genus](../../../../../Combinatorics/set-partitions/genus-of-a-set-partition/chord-count-eq-partition-genus-count.md)
- [The Hermite kernel of the Gaussian unitary ensemble](../../../../../Probability/point-processes/determinantal-spectral-processes/gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)

## Sources

- J. Harer and D. Zagier, [*The Euler characteristic of the moduli space of curves*](https://doi.org/10.1007/BF01390325), Invent. Math. 85 (1986), §§2–3 (not read; unverified).
