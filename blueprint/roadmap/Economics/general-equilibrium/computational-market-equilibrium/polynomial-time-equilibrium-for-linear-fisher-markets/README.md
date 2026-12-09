# Polynomial-time equilibrium for linear Fisher markets

Equilibrium prices of a linear Fisher market with integral data and positive budgets, in which every good is wanted by some buyer, can be computed exactly by a combinatorial primal–dual algorithm with $O(n^4(\log n + n\log U + \log M))$ maximum-flow computations, where $n$ is the number of goods, $U$ the largest utility rate and $M$ the total money.

## Idea

The equilibria of a linear Fisher market are the optimal solutions of the Eisenberg–Gale convex program. Devanur, Papadimitriou, Saberi and Vazirani extend the primal–dual paradigm of combinatorial optimization from linear programs to this convex program and its KKT conditions. Prices only increase; a max-flow network certifies at each step that all goods could be sold, and the surplus money of the buyers measures the distance to equilibrium. Raising prices changes the buyers' optimal goods; balanced flows control that change. The theorem is stated as a planned statement whose proof is still to be broken down; the network, its Invariant as a Hall condition, and the equality edges kept outside a tight set are stated with proofs.

## Statements

- [A primal–dual algorithm computes linear Fisher market equilibria in polynomial time](primal-dual-algorithm-computes-linear-fisher-equilibrium.md)
- [Equality subgraph and flow network of a price vector](equality-subgraph-and-flow-network-of-a-price-vector.md)
- [The Invariant is a Hall condition](the-invariant-is-a-hall-condition.md)
- [Goods outside a tight set keep an equality edge](goods-outside-a-tight-set-keep-an-equality-edge.md)

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 2 (the model, the integrality normalization and the Eisenberg–Gale program), Sections 5–7 (the network, Lemmas 5.1, 6.4, 7.1 and 7.2) and Section 8 (balanced flows, Algorithm 2, Theorem 8.12). Locators are to the published article, read from the copy on the fourth author's university page.
