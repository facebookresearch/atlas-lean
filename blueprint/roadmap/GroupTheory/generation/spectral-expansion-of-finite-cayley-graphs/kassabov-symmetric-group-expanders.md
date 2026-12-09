# Kassabov's uniform bounded-degree expanders for alternating and symmetric groups

There exist absolute constants $k \in \mathbb{N}$ and $\varepsilon > 0$ such that every alternating group $A_n$ and symmetric group $S_n$ ($n \ge 5$) admits a symmetric generating set of size at most $k$ with Kazhdan constant at least $\varepsilon$.

There exist universal constants $k \in \mathbb{N}$ and $\varepsilon > 0$ (independent of $n$) such that for every integer $n \ge 5$, each of the alternating group $A_n$ and the symmetric group $S_n$ possesses a symmetric generating set $T \subseteq G \setminus \{1\}$ of cardinality $|T| \le k$ whose Kazhdan constant satisfies

$$\kappa(G, T) \ge \varepsilon.$$

Equivalently, the family of bounded-degree Cayley graphs $\mathrm{Cay}(A_n, T_n)$ (and likewise $\mathrm{Cay}(S_n, T'_n)$) for $n \ge 5$ has degree at most $k$ and uniform one-sided normalized spectral gap bounded below by $\varepsilon^2 / (2k) > 0$.

## Depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)

## Proof depends on

- [Kazhdan constant of a finite group with respect to a subset](kazhdan-constant-of-a-finite-group.md)
- [Two-sided equivalence between Kazhdan constant and Cayley spectral gap](kazhdan-constant-spectral-gap-equivalence.md)
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/alternating-group-simple.md)

## Expansion

Decompose Kassabov's construction into: (1) uniform Kazhdan constants for elementary linear groups $\mathrm{EL}_d(R)$ over finitely generated rings $R$ (Kassabov's universal-lattice property $(\tau)$ for $\mathrm{SL}_d(\mathbb{F}_q[x_1, \dots, x_m])$), (2) embedding direct powers $\mathrm{SL}_3(\mathbb{F}_{2^r})^{m}$ into $A_N$ via cube-coordinate block actions on $\mathbb{F}_{2^r}^3 \setminus \{0\}$, (3) extending the Kazhdan bound from special cube degrees $N = (2^{3r}-1)^6$ to all $n \ge 5$ by overlapping copies of $A_N$ inside $A_n$ using bounded-overlap coverings, and (4) passing from $A_n$ to $S_n$ by adjoining a single transposition.

## Sources

- M. Kassabov, *Symmetric groups and expander graphs*, Invent. Math. 170(2) (2007), 327–354, Theorem 1, [DOI: 10.1007/s00222-007-0065-y](https://doi.org/10.1007/s00222-007-0065-y).
- M. Kassabov, *Universal lattices and unbounded rank expanders*, Invent. Math. 170(2) (2007), 297–326, [DOI: 10.1007/s00222-007-0064-z](https://doi.org/10.1007/s00222-007-0064-z).
