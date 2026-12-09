# Flip-breakability characterizes monadically dependent graph classes

Monadically dependent graph classes have a purely combinatorial characterization: in every large vertex set one can find two large subsets that a bounded number of flips pushes far apart.

A *$k$-flip* of a graph $G$ is obtained by partitioning $V(G)$ into $k$ parts and, for every pair $X, Y$ of parts (possibly $X = Y$), either keeping the adjacency between $X$ and $Y$ or complementing it. A graph class $\mathcal{C}$ is *flip-breakable* if for every radius $r \in \mathbb{N}$ there are a function $N_r \colon \mathbb{N} \to \mathbb{N}$ and a constant $k_r \in \mathbb{N}$ such that for all $m \in \mathbb{N}$, $G \in \mathcal{C}$ and $W \subseteq V(G)$ with $|W| \ge N_r(m)$ there are subsets $A, B \subseteq W$ with $|A|, |B| \ge m$ and a $k_r$-flip $H$ of $G$ in which the distance between $A$ and $B$ exceeds $r$.

**Theorem (Dreier, Mählmann, Toruńczyk).** A class of graphs is [monadically dependent](monadically-stable-and-monadically-dependent-classes.md) if and only if it is flip-breakable.

Here the source uses the [transduction characterization of monadic dependence](transduction-obstructions-for-monadic-stability-and-dependence.md): the class does not transduce the class of all finite graphs.

**Background remarks (not part of the statement).**

- The proof is algorithmic: for every monadically dependent class $\mathcal{C}$ and radius $r$ there are an unbounded function $f_r \colon \mathbb{N} \to \mathbb{N}$, a constant $k_r$ and an algorithm that, given $G \in \mathcal{C}$ and $W \subseteq V(G)$, computes in time $O_{\mathcal{C}, r}(|V(G)|^2)$ subsets $A, B \subseteq W$ with $|A|, |B| \ge f_r(|W|)$ and a $k_r$-flip $H$ of $G$ in which the distance between $A$ and $B$ exceeds $r$.
- On the other side of the dichotomy the same paper shows that first-order model checking is AW[$*$]-hard on every hereditary graph class that is not monadically dependent. This is the hardness half of the conjecture that a hereditary graph class has fixed-parameter tractable first-order model checking exactly when it is monadically dependent.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Transduction obstructions for monadic stability and dependence](transduction-obstructions-for-monadic-stability-and-dependence.md)
- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Expansion

The algorithmic theorem, the hardness theorem and the forbidden-pattern characterization of monadic dependence are separate results for separate pages; the proof of the characterization is long (insulators, prepatterns, the algorithmic theorem) and should be split. The definition of $k$-flips is shared with the [flip-width page](flip-width.md), whose expansion lists a common definition page.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, "Flip-breakability: a combinatorial dichotomy for monadically dependent graph classes", STOC 2024, 1550–1560, [doi:10.1145/3618260.3649739](https://doi.org/10.1145/3618260.3649739), published under CC BY 4.0; read in the open copy of the published version in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531), whose numbering is cited first, and in the full version [arXiv:2403.15201v2](https://arxiv.org/abs/2403.15201v2) ([PDF](https://arxiv.org/pdf/2403.15201v2), [HTML](https://arxiv.org/html/2403.15201v2)): in the published version, Section 1, paragraph on transductions (p. 1551) and paragraph on monadic dependence (p. 1552), Conjecture 1.1 (p. 1552), the definition of $k$-flips in Section 2 (p. 1552), Definition 2.1 (flip-breakability), Theorem 2.2 (characterization) and Theorem 2.3 (quadratic-time algorithm) (p. 1553), and Theorem 2.7 (AW[$*$]-hardness, p. 1555); in the full version, the same items are Definition 1.2, Theorem 1.3, Theorem 13.2, Conjecture 1.1 and Theorem 1.7.
