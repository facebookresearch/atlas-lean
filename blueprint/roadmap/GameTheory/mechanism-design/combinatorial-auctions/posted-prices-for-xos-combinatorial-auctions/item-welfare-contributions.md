# Item welfare contributions

Fix an algorithm $\mathcal A$ that maps each profile $v = (v_1, \dots, v_n)$ of [XOS valuations](xos-valuations-and-additive-representatives.md) to an allocation $X = \mathcal A(v)$. For $j \in X_i$, let $A_i$ be an additive representative of $v_i$ for $X_i$ and set $\mathrm{SW}_j(v) = A_i(\{j\})$, and set $\mathrm{SW}_j(v) = 0$ for unallocated $j$; then $\sum_j \mathrm{SW}_j(v) = \mathrm{SW}(\mathcal A(v))$.

## Depends on

- [XOS valuations and additive representatives](xos-valuations-and-additive-representatives.md)

## Proof depends on

None.

## Sources

- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015), 123–135, doi:10.1137/1.9781611973730.10, Section 3, the definition before Lemma 3.1 (p. 128).
