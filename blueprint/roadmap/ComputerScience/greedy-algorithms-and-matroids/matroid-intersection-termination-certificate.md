# Matroid intersection termination certificate

This page concerns what the augmenting path algorithm for two matroids outputs once its exchange graph has no augmenting path left. It compares the size of the final common independent set with the ranks of the set of elements that can reach $X_2$ and of its complement.

Let $M_1 = (S, \mathcal I_1)$ and $M_2 = (S, \mathcal I_2)$ be matroids on a common finite ground set $S$, given by independence oracles, with rank functions $r_1$ and $r_2$. Here $r_i(A)$ is the largest size of a set of $\mathcal I_i$ contained in $A \subseteq S$. For a common independent set $I \in \mathcal I_1 \cap \mathcal I_2$, write $I + x$ for $I \cup \{x\}$ and $I - y + x$ for $(I \setminus \{y\}) \cup \{x\}$. The *exchange graph* $D(I)$ is the directed bipartite graph on $I$ and $S \setminus I$ with these arcs, for $y \in I$ and $x \notin I$:
- an arc $y \to x$ whenever $I - y + x \in \mathcal I_1$;
- an arc $x \to y$ whenever $I - y + x \in \mathcal I_2$.

Let $X_1 = \{x \notin I : I + x \in \mathcal I_1\}$ and $X_2 = \{x \notin I : I + x \in \mathcal I_2\}$. A path has *no shortcuts* when $D(I)$ has no arc from one of its vertices to a vertex two or more steps further along it. The symmetric difference is $I \triangle P = (I \setminus P) \cup (P \setminus I)$.

**Algorithm.** Start with $I = \emptyset$ and repeat:
- if $D(I)$ has a path from $X_1$ to $X_2$, take one with no shortcuts, for example a shortest one, and replace $I$ by the symmetric difference $I \triangle P$ with its vertex set $P$;
- otherwise stop, and output $I$ together with $U = \{z \in S : z \text{ can reach } X_2 \text{ in } D(I)\}$.

**Theorem.** At termination, $|I| = r_1(U) + r_2(S \setminus U)$. Since every common independent set $J$ has $|J| \le r_1(U) + r_2(S \setminus U)$, as in [Edmonds' min-max formula](../../Combinatorics/matroid-theory/matroid-intersection-theorem/edmonds-matroid-intersection.md), $I$ is a maximum common independent set.

**Proof.** At termination, $X_2 \subseteq U$ and $X_1 \cap U = \emptyset$. If $|I \cap U| < r_1(U)$, some $x \in U \setminus I$ has $(I \cap U) + x \in \mathcal I_1$. Then some $y \in I \setminus U$ has $I - y + x \in \mathcal I_1$, and the arc $y \to x$ puts $y$ in $U$, a contradiction. Symmetrically, $|I \setminus U| = r_2(S \setminus U)$.

## Depends on

None.

## Proof depends on

- [Edmonds' matroid intersection theorem](../../Combinatorics/matroid-theory/matroid-intersection-theorem/edmonds-matroid-intersection.md)
- [Augmenting paths enlarge common independent sets](augmenting-paths-enlarge-common-independent-sets.md)

## Background

- [Matroid greedy algorithm](matroid-greedy-algorithm/README.md)

## Sources

- M. X. Goemans, *18.438 Advanced Combinatorial Optimization*, Lecture 11 "Matroid intersection" (scribe notes, 22 October 2009), MIT, <https://math.mit.edu/~goemans/18438F09/lec11.pdf>:
    - the proof that the final $I$ and $U$ attain equality.
