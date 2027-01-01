# Ultraproducts of amplifications of a factor

Use the [tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md), with ultrafilters on arbitrary index sets. Let $M$ be a II$_1$ factor, let $\mathcal U$ be an ultrafilter on a set $I$, and let $(t_i)_{i \in I}$ be positive real numbers with $\lim_{i \to \mathcal U} t_i = t$ for some $t \in (0, \infty)$. Then there is a trace-preserving isomorphism

$$
\prod_{\mathcal U} M^{t_i} \cong (M^{\mathcal U})^t .
$$

In particular $(M^t)^{\mathcal U} \cong (M^{\mathcal U})^t$ for every $t > 0$, and $\prod_{\mathcal U} M^{t_i} \cong (M^t)^{\mathcal U}$.

## Depends on

- [Conventions for tracial ultraproduct questions](tracial-ultraproduct-conventions.md)

## Proof depends on

None.

## Expansion

A good expansion takes an integer $k > t$, so that $t_i \le k$ for all $i$ in a set of $\mathcal U$, realizes the $M^{t_i}$ with $i$ in this set as corners of the one matrix algebra $\mathbb M_k(M)$, and identifies the ultraproduct of these corners with a corner of $\mathbb M_k(M^{\mathcal U})$. The other $t_i$ may be unbounded; the ultraproduct does not depend on them.

## Sources

- ATLAS, [Conventions for tracial ultraproduct questions](tracial-ultraproduct-conventions.md), for the definitions only. The main result is derived here.
