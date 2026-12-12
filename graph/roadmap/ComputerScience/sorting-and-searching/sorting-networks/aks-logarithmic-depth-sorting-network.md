# Ajtai–Komlós–Szemerédi (AKS) theorem: O(log n)-depth and O(n log n)-size sorting networks

There exist explicit oblivious comparator sorting networks on $n$ wires achieving asymptotically optimal logarithmic depth $O(\log n)$ and $O(n \log n)$ comparators, beating Batcher's $O(\log^2 n)$-depth constructions.

**Theorem (Ajtai, Komlós, and Szemerédi, 1983).** For every integer $n \ge 2$, there exists a deterministic, explicit comparator sorting network on $n$ wires that correctly sorts every input sequence of length $n$ in

$$
O(\log n) \text{ parallel depth} \qquad \text{and} \qquad O(n \log n) \text{ comparators.}
$$

In particular, comparator sorting networks match the information-theoretic $\Omega(\log n)$ depth and $\Omega(n \log n)$ size lower bounds simultaneously up to constant factors.

## Depends on

- [Comparator network](sorting-networks-and-the-zero-one-principle/network.md)
- [The 0-1 principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)

## Proof depends on

- [The 0-1 principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)
- [Constant-degree expanders exist on every finite vertex set](../../../GraphTheory/graph-families-and-operations/explicit-and-random-expander-constructions/constant-degree-expanders-exist.md)

## Expansion

Formalize $\varepsilon$-halvers (constant-depth comparator networks built from constant-degree bipartite expander graphs such that for every $k \le n/2$, at most $\varepsilon k$ of the $k$ smallest items end in the top half, and symmetrically for the largest items) and $\varepsilon$-nearsorters via iterated halving. Construct the AKS (or Paterson 1990 simplified) separator tree of depth $\log_2 n$: at each synchronous round, maintain bags of items at tree nodes, apply a constant-depth $\varepsilon$-separator at every bag to route extreme fringes to the parent bag and middle items to the left/right children, prove by potential/stranger-count induction that the fraction of misplaced (stranger) items decays exponentially per round until after $O(\log n)$ rounds every leaf bag holds its exact sorted segment.

## Sources

- M. Ajtai, J. Komlós, and E. Szemerédi, "An $O(n \log n)$ sorting network", *Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC 1983)*, 1–9.
- M. S. Paterson, "Improved sorting networks with $O(\log N)$ depth", *Algorithmica* 5(1–4) (1990), 75–92.
