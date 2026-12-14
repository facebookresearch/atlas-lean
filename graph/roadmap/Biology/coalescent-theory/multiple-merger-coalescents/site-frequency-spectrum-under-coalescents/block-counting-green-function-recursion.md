# First-jump recursion for the block-counting Green function

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Let $g(n,m)$ be the [Green function](block-counting-green-function.md) of its [block-counting process](../../coalescents/block-counting-generator.md), let $q_{ij}$ be that process's generator entries, and let $p_{ij}$ be its [embedded jump probabilities](embedded-block-counting-jump-probabilities.md).

For every integer $m\ge2$,

$$
g(m,m)=\frac{1}{-q_{mm}}.
$$

For every pair of integers $n>m\ge2$,

$$
g(n,m)=\sum_{r=m}^{n-1}p_{nr}\,g(r,m).
$$

The case $n=m$ is governed by the first display, not by the recursive display.

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [A nonzero Λ gives a positive merger rate from two blocks on](total-merger-rate-pos.md)
- [Embedded jump probabilities of the Λ-coalescent block-counting process](embedded-block-counting-jump-probabilities.md)
- [Green function of the Λ-coalescent block-counting process](block-counting-green-function.md)

## Proof depends on

- The source's decomposition according to the first jump of $Y_t$, including the diagonal value, in arXiv:1305.6043, display eq:grec.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: the first-jump recursion and its diagonal condition in the discussion of the expected site-frequency spectrum; arXiv:1305.6043, label eq:grec.
