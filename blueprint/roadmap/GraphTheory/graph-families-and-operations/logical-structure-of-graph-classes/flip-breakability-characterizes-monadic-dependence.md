# Flip-breakability characterizes monadically dependent graph classes

Monadically dependent graph classes, the conjectured limit of tractable first-order model checking, have a purely combinatorial characterization: in every large vertex set one can find two large subsets that a bounded number of flips pushes far apart.

A *$k$-flip* of a graph $G$ is obtained by partitioning $V(G)$ into $k$ parts and, for every pair $X, Y$ of parts (possibly $X = Y$), either keeping the adjacency between $X$ and $Y$ or complementing it. A graph class $\mathcal{C}$ is *flip-breakable* if for every radius $r \in \mathbb{N}$ there are a function $N_r \colon \mathbb{N} \to \mathbb{N}$ and a constant $k_r \in \mathbb{N}$ such that for all $m \in \mathbb{N}$, $G \in \mathcal{C}$ and $W \subseteq V(G)$ with $|W| \ge N_r(m)$ there are subsets $A, B \subseteq W$ with $|A|, |B| \ge m$ and a $k_r$-flip $H$ of $G$ in which the distance between $A$ and $B$ exceeds $r$.

**Theorem (Dreier, Mählmann, Toruńczyk).** A class of graphs is [monadically dependent](monadically-stable-and-monadically-dependent-classes.md) if and only if it is flip-breakable.

Here, as in the source, a graph class is monadically dependent when it does not [transduce](first-order-transduction-of-graph-classes.md) the class of all graphs. The proof is algorithmic: for a fixed monadically dependent class and radius, the sets $A$, $B$ and the flip $H$ can be computed in time quadratic in the number of vertices. On the other side of the dichotomy the same paper shows that first-order model checking is AW[$*$]-hard on every hereditary class that is not monadically dependent.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Expansion

The hardness theorem (Theorem 1.7) and the forbidden-pattern characterization (Theorem 1.6) are separate results for separate pages; the proof of Theorem 1.3 is long (insulators, prepatterns, the algorithmic Theorem 13.2) and should be split. A definition page for $k$-flips can be shared with the flip-width page.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, "Flip-breakability: a combinatorial dichotomy for monadically dependent graph classes", STOC 2024, 1550–1560, [doi:10.1145/3618260.3649739](https://doi.org/10.1145/3618260.3649739); read in the full version [arXiv:2403.15201v2](https://arxiv.org/abs/2403.15201v2), whose numbering is cited here: Section 1, Definition 1.2 (flip-breakability) and Theorem 1.3 (characterization), the paragraph defining $k$-flips, the algorithmic remark citing Theorem 13.2, Theorem 1.7 (AW[$*$]-hardness on hereditary monadically independent classes) and the recalled definition of monadic independence via transductions.
