# Discretizing samples one at a time moves their sum by at most their number

Let $p \ge 2$ and $k \ge 0$ be integers and let $x_1, \dots, x_k \in \mathbb{T}$. With the [rounding](periodic-normal-distribution-and-its-discretization.md) $\lfloor \cdot \rceil$ applied to the representatives of the $x_i$ in $[0, 1)$, the integer $\sum_{i=1}^{k} \lfloor p x_i \rceil$ and the real number $p \sum_{i=1}^{k} x_i$ lie at distance at most $k$ from each other in $\mathbb{R}/p\mathbb{Z}$.

## Expansion

A good expansion adds a page bounding the distance between a real number and the integer closest to it by $1/2$.

## Depends on

- [The periodic normal distribution and its discretization](periodic-normal-distribution-and-its-discretization.md)

## Proof depends on

None.

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: the proof of Claim 5.2, p. 32, which uses the statement without proof; its proof is derived here. <https://arxiv.org/abs/2401.03703v1>
