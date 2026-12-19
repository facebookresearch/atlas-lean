# Splitting a zero list by distance to the complement

**Lemma (from the proof of Lebl, §8.2.3, Theorem 8.2.7, pp. 205–206).** Let $U\subsetneq\mathbb C$ be open. Let $(a_n)$ list points in $U$ whose underlying set has no limit point in $U$, with each point occurring only finitely many times. Write $F=\mathbb C\setminus U$ and $d(z,F)=\inf_{p\in F}|z-p|$. Split the list by whether $d(a_n,F)<1/(|a_n|+1)$. If the list satisfying the strict inequality is infinite, its distances to $F$ tend to zero. If the other list is infinite, its moduli tend to infinity.

## Proof

For any $R\ge0$ and $\varepsilon>0$, the points satisfying $|z|\le R$ and $d(z,F)\ge\varepsilon$ form a compact subset of $U$. It contains only finitely many terms of the list: otherwise, finite repetition gives infinitely many distinct points and hence a limit point in $U$.

In the first list, $d(a_n,F)\ge\varepsilon$ implies $|a_n|<1/\varepsilon-1$, so only finitely many terms have distance at least $\varepsilon$. In the second list, $|a_n|\le R$ implies $d(a_n,F)\ge1/(R+1)$, so each bounded disc contains only finitely many terms.

## Depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Every infinite subset of a compact space has a limit point](../../../Topology/compactness/compact-implies-limit-point-compact.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.3, proof of Theorem 8.2.7, pp. 205–206: the definition of the split and the compactness argument for each list.
