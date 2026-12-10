# Maximum number of two-way dual-donor transplants

In a [dual-donor exchange pool](dual-donor-exchange-pools-and-exchanges.md) $E$, write $n(\cdot)$ for its type counts and let

$$\begin{aligned}
N_1 &= n(A{-}A{-}B) + n(A{-}O{-}B) + n(A{-}B{-}B),\\
N_2 &= n(A{-}O{-}B) + n(A{-}B{-}B) + n(B{-}B{-}A) + n(B{-}O{-}A),\\
N_3 &= n(A{-}A{-}B) + n(A{-}O{-}B) + n(B{-}O{-}A) + n(B{-}A{-}A),\\
N_4 &= n(B{-}B{-}A) + n(B{-}O{-}A) + n(B{-}A{-}A).
\end{aligned}$$

Over all sets of pairwise disjoint two-way exchanges in $E$, the largest number of patients who receive transplants is $2 \min\{N_1, N_2, N_3, N_4\}$.

## Depends on

- [Dual-donor exchange pools and exchanges](dual-donor-exchange-pools-and-exchanges.md)

## Proof depends on

- [Only A–B triples can take part in two-way dual-donor exchanges](only-a-b-triples-can-take-part-in-two-way-dual-donor-exchanges.md): every two-way exchange joins a triple of type $A - Y - B$ with one of type $B - Y' - A$, where $Y, Y' \in \{O, A, B\}$.
- [Kőnig's theorem for finite bipartite graphs](../../../../GraphTheory/matchings-and-flows/k-nig-s-theorem/konig-matching-cover.md): a finite bipartite graph has a matching and a vertex cover of the same size.

In a two-way exchange the four donors are split so that the $A$ patient gets two donors of types in $\{O, A\}$ and the $B$ patient two of types in $\{O, B\}$. Checking the nine pairs of essential types, the exchange is possible exactly for $A{-}A{-}B$ with $B{-}B{-}A$ or $B{-}O{-}A$; $A{-}B{-}B$ with $B{-}A{-}A$ or $B{-}O{-}A$; and $A{-}O{-}B$ with any of the three. For example, $A{-}A{-}B$ with $B{-}A{-}A$ leaves only one donor of type $B$ for the $B$ patient. Let $\Gamma$ be the bipartite graph on the essential triples of $E$, $A$ patients on one side and $B$ patients on the other, whose edges are these possible exchanges. Sets of disjoint two-way exchanges are then exactly the matchings of $\Gamma$, and each exchange gives two transplants.

Each of the four groups of types in $N_1, \dots, N_4$ meets every edge of $\Gamma$, so a matching has at most $\min_i N_i$ edges. Conversely, take a vertex cover $C$ of minimum size. If some triple of a type $T$ is outside $C$, then every triple of a type adjacent to $T$ is in $C$, so removing all triples of type $T$ from $C$ leaves a cover; as $C$ has minimum size, it contains all or none of the triples of each type. Let $S$ be the set of $A$-patient types all of whose triples lie in $C$; $C$ also contains every $B$-patient type adjacent to a type outside $S$. If $A{-}O{-}B \notin S$, then $C$ contains all three $B$-patient types, adjacent to $A{-}O{-}B$, and $|C| \ge N_4$. Otherwise there are four cases. If $S$ is all three $A$-patient types, $|C| \ge N_1$. If $S = \{A{-}O{-}B, A{-}B{-}B\}$, $C$ contains $B{-}B{-}A$ and $B{-}O{-}A$, the neighbours of $A{-}A{-}B$, so $|C| \ge N_2$. If $S = \{A{-}O{-}B, A{-}A{-}B\}$, $C$ contains $B{-}A{-}A$ and $B{-}O{-}A$, the neighbours of $A{-}B{-}B$, so $|C| \ge N_3$. If $S = \{A{-}O{-}B\}$, $C$ contains all $B$-patient types and $|C| \ge N_4$. So $|C| \ge \min_i N_i$, and Kőnig's theorem gives a matching with $|C|$ edges. The source instead proves that its sequential algorithm attains the bound; the page replaces that case analysis with Kőnig's theorem and leaves the algorithm aside.

## Sources

- Haluk Ergin, Tayfun Sönmez and M. Utku Ünver, "Dual-donor organ exchange", Econometrica 85 (2017), 1645–1671, Theorem 1 (Section 5) and its proof (Appendix A); read in the copy of the published article posted on the third author's publications page. <https://doi.org/10.3982/ECTA13971>
