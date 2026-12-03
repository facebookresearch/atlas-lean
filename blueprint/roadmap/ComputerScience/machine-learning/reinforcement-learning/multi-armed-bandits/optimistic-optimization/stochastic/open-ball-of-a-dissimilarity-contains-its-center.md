# An open ball of a dissimilarity contains its center

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a set $\mathcal X$, let $x \in \mathcal X$ and $\varepsilon > 0$.
Then the [open ball](open-ball-of-a-dissimilarity.md) $B(x, \varepsilon)$ contains $x$.

## Proof

As $\ell(x, x) = 0 < \varepsilon$.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 4.1: immediate from Definition 2 and the definition
  of open balls after it, as $\ell(x, x) = 0 < \varepsilon$.

## Depends on

- [Dissimilarity](dissimilarity.md)
- [Open ball of a dissimilarity](open-ball-of-a-dissimilarity.md)
