# Lower-degree approximation for short moment-curve arcs

**Lemma (coordinate form of Bourgain–Demeter–Guth, Section 8, proof of Lemma 8.2, third observation after (23)).** Let $n$ and $k$ be integers with $3\le k\le n$. Let $0<\sigma\le 1$ and $C>0$, and suppose $0<R\le C\sigma^{-(k-1)}$. For each $s\in[0,\sigma]$, the Euclidean distance between the degree-$n$ moment-curve point and the degree-$(k-1)$ point embedded in $\mathbb R^n$ by appending $n-k+1$ zeros satisfies

$$
\big\|(s,s^2,\ldots,s^n)-(s,s^2,\ldots,s^{k-1},0,\ldots,0)\big\|_2
\le \sqrt{n-k+1}\,CR^{-1}.
$$

The first $k-1$ coordinates agree. Each remaining coordinate has size $s^j\le\sigma^k$ for $k\le j\le n$, since $0\le s\le\sigma\le 1$. Thus the distance is at most $\sqrt{n-k+1}\,\sigma^k$. The radius bound gives $\sigma^k\le\sigma^{k-1}\le CR^{-1}$.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, proof of Lemma 8.2, opening reduction to the critical radius and third observation immediately after (23), [arXiv:1512.01565v3, p. 16](https://arxiv.org/pdf/1512.01565v3#page=16), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
