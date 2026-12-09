# Qnet characterization of level-1 networks

This page asks when a collection of four-leaved level-1 networks (quarnets), one on each 4-element subset of a finite set $X$, is exactly the set of quarnets induced by a single binary level-1 network on $X$. It is the network analogue of the Colonius–Schulze characterization of the quartet systems of trees.

**Definitions.** Let $X$ be a finite set with $|X| \ge 4$ and $N$ a binary level-1 phylogenetic network on $X$ (an unrooted network with leaf set $X$ and every vertex of degree 1 or 3, in which no two cycles share a vertex). For $A \subseteq X$, $N|_A$ is obtained by deleting all edges not on a path between two elements of $A$, removing isolated vertices, and repeatedly suppressing degree-2 vertices and parallel edges. A **quarnet** (qnet) is a binary level-1 network on four leaves; there are four types: $a \ominus b \,|\, c \ominus d$ (a quartet tree), $a \oplus b \,|\, c \ominus d$ (one cycle and a non-trivial cut-edge), $a \oplus b \,|\, c \oplus d$ (two cycles), and $a \oplus b \oplus c \oplus d$ (a single 4-cycle with leaves in this cyclic order). In $a \star b \,|\, c \diamond d$ (with $\star, \diamond \in \{\ominus, \oplus\}$) the non-trivial cut-edge separates $\{a, b\}$ from $\{c, d\}$; $\ominus$ means that the two leaves on that side form a cherry, and $\oplus$ that they hang from a cycle on that side. A qnet system $\mathcal{F}$ on $X$ is a collection of qnets whose leaf sets are contained in $X$; it is

- **minimally dense** if every 4-subset of $X$ is the leaf set of exactly one qnet in $\mathcal{F}$;
- **consistent** if any two qnets of $\mathcal{F}$ induce isomorphic networks on every common 3-subset;
- **cyclative** if $a \oplus b \oplus c \oplus d,\ x \oplus a \oplus c \oplus d \in \mathcal{F}$ imply $a \oplus b \oplus d \oplus x \in \mathcal{F}$;
- **saturated** if, for all distinct $a, b, c, d, x \in X$, each qnet $a \star b \,|\, c \diamond d \in \mathcal{F}$ (with $\star, \diamond \in \{\ominus, \oplus\}$) forces one of the four qnets $a \star b \,|\, c \circ x$ or $a \circ x \,|\, c \diamond d$ (with $\circ \in \{\ominus, \oplus\}$) to lie in $\mathcal{F}$ (the qnet analogue of quartet saturation: $ab|cd$ forces $ab|cx$ or $ax|cd$).

Write $\mathcal{F}(N) = \{N|_A : A \subseteq X, |A| = 4\}$.

**Theorem.** A minimally dense qnet system $\mathcal{F}$ on $X$ equals $\mathcal{F}(N)$ for some binary level-1 network $N$ on $X$, which is then unique, if and only if $\mathcal{F}$ is consistent, cyclative and saturated.

## Expansion

The model result is the Colonius–Schulze theorem: a quartet system is the quartet set $\mathcal{Q}(T)$ of a unique phylogenetic tree iff it is thin (one quartet per support) and saturated. For this theorem, the quartets exhibited by cut-edges of the qnets in $\mathcal{F}$ form a thin saturated system, so they come from a unique tree $T$; each high-degree vertex of $T$ is then replaced by a cycle, and cyclativity makes the cyclic orders read off the 4-cycle qnets glue into a single cyclic order around each such vertex.

## Sources

- K. T. Huber, V. Moulton, C. Semple, T. Wu, "Quarnet inference rules for level-1 networks", Bulletin of Mathematical Biology (2018), Theorem 2, <https://doi.org/10.1007/s11538-018-0450-2> (PMC6061523).
