# Augmenting paths enlarge common independent sets

This page concerns one augmentation step of the augmenting path algorithm for the intersection of two matroids. It asks what happens to a common independent set when it is changed along a shortcut-free path of its exchange graph.

Let $M_1 = (S, \mathcal I_1)$ and $M_2 = (S, \mathcal I_2)$ be matroids on a common finite ground set $S$, given by independence oracles. For a common independent set $I \in \mathcal I_1 \cap \mathcal I_2$, write $I + x$ for $I \cup \{x\}$ and $I - y + x$ for $(I \setminus \{y\}) \cup \{x\}$. The *exchange graph* $D(I)$ is the directed bipartite graph on $I$ and $S \setminus I$ with these arcs, for $y \in I$ and $x \notin I$:
- an arc $y \to x$ whenever $I - y + x \in \mathcal I_1$;
- an arc $x \to y$ whenever $I - y + x \in \mathcal I_2$.

Let $X_1 = \{x \notin I : I + x \in \mathcal I_1\}$ and $X_2 = \{x \notin I : I + x \in \mathcal I_2\}$.

A path from $X_1$ to $X_2$ in $D(I)$ alternates between $S \setminus I$ and $I$. Write it as $x_0, y_1, x_1, \dots, y_m, x_m$ with $x_0 \in X_1$, $x_m \in X_2$, each $x_i \notin I$ and each $y_i \in I$. The path has *no shortcuts* when all three of these conditions hold:
- no $x_i$ with $i > 0$ lies in $X_1$;
- no $x_i$ with $i < m$ lies in $X_2$;
- $D(I)$ has no arc from a vertex of the path to a vertex two or more steps further along it.

Equivalently, add a source with an arc to every element of $X_1$ and a sink with an arc from every element of $X_2$. The path then has no shortcuts when the source-to-sink path it extends to has no arc of this enlarged graph from one of its vertices to a vertex two or more steps further along. A shortest path from $X_1$ to $X_2$ is one example. An *augmentation* takes a path from $X_1$ to $X_2$ in $D(I)$ with no shortcuts and replaces $I$ by the symmetric difference $I \triangle P = (I \setminus P) \cup (P \setminus I)$, where $P$ is the path's vertex set.

**Lemma.** Each augmentation yields a common independent set of size $|I| + 1$.

**Proof.** Add a new element $t$ that is independent of everything. In the single-matroid exchange graph of $M_1$, the arcs of $P$ together with an arc from $t$ to the first vertex form a perfect matching between $(I \cap P) + t$ and $P \setminus I$. Because $P$ has no shortcuts, this matching is unique, and a unique perfect matching certifies that $(I + t) \triangle P$ is independent. So $I \triangle P \in \mathcal I_1$. The same argument, matching $t$ to the last vertex, gives $I \triangle P \in \mathcal I_2$.

## Depends on

None.

## Proof depends on

None.

## Background

- [Matroid greedy algorithm](matroid-greedy-algorithm/README.md)

## Sources

- M. X. Goemans, *18.438 Advanced Combinatorial Optimization*, Lecture 11 "Matroid intersection" (scribe notes, 22 October 2009), MIT, <https://math.mit.edu/~goemans/18438F09/lec11.pdf>:
    - the proof that $I \triangle P$ is common independent.
