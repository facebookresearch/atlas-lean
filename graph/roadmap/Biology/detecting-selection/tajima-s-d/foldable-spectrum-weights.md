# When an unfolded weight vector can be folded

In a sample of $n\ge 2$ sequences, let $\xi_k$ count sites with $k$ derived copies
and set $\hat\theta_k=k\xi_k$ for $1\le k<n$. For $1\le i\le m=\lfloor n/2\rfloor$,
the [folded class estimate](folded-weighted-estimator.md) satisfies

$$
\hat\theta_i^*=\frac{n-i}{n}\hat\theta_i+\frac{i}{n}\hat\theta_{n-i}.
$$

Let $w$ be a real vector of estimator weights summing to $1$, or the difference
of two such vectors. There is a folded vector $w^*$ giving the same linear statistic

$$
\sum_{k=1}^{n-1}w_k\hat\theta_k=\sum_{i=1}^m w_i^*\hat\theta_i^*
$$

for **every** unfolded spectrum if and only if

$$
iw_i=(n-i)w_{n-i}\qquad(1\le i\le m).
$$

The matching weights, with $d_i=2$ for $2i=n$ and $d_i=1$ otherwise, are

$$
w_i^*=\frac{n w_i}{(n-i)d_i}=\frac{n w_{n-i}}{i d_i}
      =\frac{w_i+w_{n-i}}{d_i}.
$$

In particular the midpoint weight is retained once, not doubled.

## Depends on

- [Achaz's weighted estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-weighted.md)
- [Folded site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/folded-count.md)
- [Weighted estimators from the folded spectrum](folded-weighted-estimator.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=120), pp. 8–9, Eqs. (17)–(20) and the paragraph on contrasts after (20).
