# Babai–Kantor–Lubotzky bounded-size logarithmic-diameter generators for finite simple groups

Every non-abelian finite simple group $G$ possesses a generating set $T$ of at most $7$ elements (symmetric size at most $14$) whose Cayley graph has logarithmic diameter $\mathrm{diam}(\mathrm{Cay}(G, S)) \le C \log |G|$.

There exists an absolute constant $C > 0$ such that every non-abelian finite simple group $G$ admits a generating set $T \subseteq G$ of cardinality $|T| \le 7$ (giving a symmetric generating set $S = (T \cup T^{-1}) \setminus \{1\}$ of size $|S| \le 14$) such that

$$\mathrm{diam}\bigl(\mathrm{Cay}(G, S)\bigr) \le C \log |G|.$$

Up to the constant $C$, this matches the information-theoretic Moore lower bound $\Omega(\log |G|)$ for bounded-degree Cayley graphs, establishing the existential counterpart to Babai's worst-case diameter conjecture.

## Depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Proof depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [The alternating group on a finite set with at least five elements is simple](../../permutation-groups/symmetric-groups/alternating-group-simple.md)

## Expansion

Split by the Classification of Finite Simple Groups: (1) alternating groups $A_n$ ($n \ge 5$) via explicit $O(1)$-size generators simulating Beneš / butterfly permutation routing networks in $O(n \log n) = O(\log |A_n|)$ steps, (2) finite simple groups of Lie type via explicit bounded generation by root $\mathrm{SL}_2(\mathbb{F}_q)$ subgroups combined with Lubotzky–Phillips–Sarnak logarithmic-diameter generators in $\mathrm{PSL}_2(\mathbb{F}_q)$, and (3) the $26$ sporadic simple groups absorbed into the constant $C$.

## Sources

- L. Babai, W. M. Kantor, and A. Lubotzky, *Small-diameter Cayley graphs for finite simple groups*, European J. Combin. 10(6) (1989), 507–522, Theorem 1, [DOI: 10.1016/s0195-6698(89)80067-8](https://doi.org/10.1016/s0195-6698(89)80067-8).
