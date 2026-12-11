# Compact exhaustion with every complementary component meeting the original complement

For every open $U\subseteq\mathbb C$ there are compact sets $K_n\subseteq U$ with $K_n\subseteq\operatorname{int}(K_{n+1})$, $\bigcup_nK_n=U$, and every compact subset of $U$ contained in some $K_n$. They can be chosen so that **every connected component** of $\widehat{\mathbb C}\setminus K_n$ meets $\widehat{\mathbb C}\setminus U$ for every $n$. Complements in this last condition are taken in the Riemann sphere, including infinity.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): start with a bounded closed exhaustion. Enlarge each term by all the complementary components wholly contained in the open set; these additions are bounded and the union is again closed and bounded.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): the increasing interiors of the original terms cover each compact subset in finitely many steps.

## Expansion

Attach the filling argument in Lemma 9.2.5, p. 213: the remaining complementary components are precisely the ones meeting the original complement, and every filled component stays inside the interior of the next enlarged compact set.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §9.2, Lemma 9.2.5, p. 213, refining §6.1, Lemma 6.1.7, p. 152.
