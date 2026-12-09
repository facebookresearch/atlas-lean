# Breuillard–Green–Tao uniform expansion for finite Suzuki groups

There exist absolute constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that every finite Suzuki simple group $\mathrm{Sz}(2^{2m+1})$ ($m \ge 1$) admits a symmetric generating set of size at most $k$ with Kazhdan constant at least $\varepsilon$.

There exist universal constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that for every integer $m \ge 1$, the finite Suzuki simple group $\mathrm{Sz}(2^{2m+1}) = {}^2 B_2(2^{2m+1})$ admits a symmetric generating set $S \subseteq \mathrm{Sz}(2^{2m+1}) \setminus \{1\}$ of cardinality $|S| \le k$ whose Kazhdan constant satisfies

$$\kappa\bigl(\mathrm{Sz}(2^{2m+1}), S\bigr) \ge \varepsilon.$$

Equivalently, the Cayley graphs $\mathrm{Cay}(\mathrm{Sz}(2^{2m+1}), S_m)$ ($m \ge 1$) have degree at most $k$ and uniform one-sided normalized spectral gap at least $\varepsilon^2 / (2k) > 0$.

## Depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)

## Proof depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Two-sided equivalence between Kazhdan constant and Cayley spectral gap](kazhdan-constant-spectral-gap-equivalence.md)
- [Non-commutative Balog–Szemerédi–Gowers theorem](../../../GraphTheory/algebraic-graph-theory/bourgain-gamburd-spectral-expansion/non-commutative-balog-szemeredi-gowers.md)

## Expansion

Decompose the Breuillard–Green–Tao proof into: (1) constructing generating pairs in $\mathrm{Sz}(q)$ ($q = 2^{2m+1}$) with controlled escape from proper subgroups, (2) establishing the product theorem for approximate subgroups inside $\mathrm{Sz}(q)$ via escape from subvarieties and Larsen–Pink dimensional bounds, and (3) applying the Bourgain–Gamburd $\ell^2$-flattening machine via non-commutative Balog–Szemerédi–Gowers and the minimal representation degree bound for $\mathrm{Sz}(q)$ to deduce a uniform spectral gap and Kazhdan constant.

## Sources

- E. Breuillard, B. Green, and T. Tao, *Suzuki groups as expanders*, Groups Geom. Dyn. 5(2) (2011), 281–299, Theorem 1.1, [DOI: 10.4171/ggd/128](https://doi.org/10.4171/ggd/128).
