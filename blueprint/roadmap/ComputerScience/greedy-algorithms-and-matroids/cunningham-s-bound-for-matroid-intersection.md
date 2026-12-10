# Cunningham's bound for matroid intersection

This page concerns the augmenting path algorithm for the intersection of two matroids given by independence oracles. It asks how few independence-oracle calls the algorithm can be implemented with when it always augments along shortest paths.

Let $M_1 = (S, \mathcal I_1)$ and $M_2 = (S, \mathcal I_2)$ be matroids on a common finite ground set $S$, given by independence oracles, with rank functions $r_1$ and $r_2$. Here $r_i(A)$ is the largest size of a set of $\mathcal I_i$ contained in $A \subseteq S$. An *oracle call* asks one of the two oracles whether a given set is independent. For a common independent set $I \in \mathcal I_1 \cap \mathcal I_2$, write $I + x$ for $I \cup \{x\}$ and $I - y + x$ for $(I \setminus \{y\}) \cup \{x\}$. The *exchange graph* $D(I)$ is the directed bipartite graph on $I$ and $S \setminus I$ with these arcs, for $y \in I$ and $x \notin I$:
- an arc $y \to x$ whenever $I - y + x \in \mathcal I_1$;
- an arc $x \to y$ whenever $I - y + x \in \mathcal I_2$.

Let $X_1 = \{x \notin I : I + x \in \mathcal I_1\}$ and $X_2 = \{x \notin I : I + x \in \mathcal I_2\}$. An *augmenting path* is a path from $X_1$ to $X_2$ in $D(I)$. A *shortest augmenting path* is one with the fewest arcs among them. For a path with vertex set $P$, the symmetric difference is $I \triangle P = (I \setminus P) \cup (P \setminus I)$.

**Algorithm (shortest augmenting paths).** Start with $I = \emptyset$ and repeat:
- if $D(I)$ has a path from $X_1$ to $X_2$, take a shortest one and replace $I$ by the symmetric difference $I \triangle P$ with its vertex set $P$;
- otherwise stop, and output $I$ together with $U = \{z \in S : z \text{ can reach } X_2 \text{ in } D(I)\}$.

An *implementation* of this algorithm fixes which oracle calls it makes to find the arcs of $D(I)$ and the sets $X_1$ and $X_2$, and which shortest augmenting path it takes at each step. Its oracle calls are counted in total, over all augmentations.

**Theorem.** Let $r = \max(r_1(S), r_2(S))$ and $n = |S|$. Always choosing shortest augmenting paths, the algorithm can be implemented so that it uses $O(r^{1.5} n)$ oracle calls in total (Cunningham).

## Depends on

None.

## Proof depends on

None.

## Background

- [Matroid greedy algorithm](matroid-greedy-algorithm/README.md)

## Sources

- M. X. Goemans, *18.438 Advanced Combinatorial Optimization*, Lecture 11 "Matroid intersection" (scribe notes, 22 October 2009), MIT, <https://math.mit.edu/~goemans/18438F09/lec11.pdf>:
    - Remark 1.
