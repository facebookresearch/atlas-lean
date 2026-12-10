# Closure test for level-1 qnet systems

This page concerns a minimally dense, consistent collection of quarnets on a set $X$ of at least five leaves. It asks which local checks decide whether the collection comes from a single binary level-1 network: closure under two-qnet inference rules, or realizability of every three of its qnets.

**Definitions.** Let $X$ be a finite set with $|X| \ge 5$. A binary level-1 phylogenetic network $N$ on $X$ is an unrooted network with leaf set $X$ and every vertex of degree 1 or 3, in which no two cycles share a vertex. For $A \subseteq X$, $N|_A$ is obtained by deleting all edges not on a path between two elements of $A$, removing isolated vertices, and repeatedly suppressing degree-2 vertices and parallel edges. A **quarnet** (qnet) is a binary level-1 network on four leaves; there are four types: $a \ominus b \,|\, c \ominus d$ (a quartet tree), $a \oplus b \,|\, c \ominus d$ (one cycle and a non-trivial cut-edge), $a \oplus b \,|\, c \oplus d$ (two cycles), and $a \oplus b \oplus c \oplus d$ (a single 4-cycle with leaves in this cyclic order). In $a \ast b \,|\, c \diamond d$ (with $\ast, \diamond \in \{\ominus, \oplus\}$) the non-trivial cut-edge separates $\{a, b\}$ from $\{c, d\}$; $\ominus$ means that the two leaves on that side form a cherry, and $\oplus$ that they hang from a cycle on that side. A qnet $F$ with leaf set $A \subseteq X$ is **displayed** by a network $N$ on $X$ if $F$ is isomorphic to $N|_A$, and a set of qnets is displayed by $N$ if each of its qnets is. A qnet system $\mathcal{F}$ on $X$ is a collection of qnets whose leaf sets are contained in $X$; it is

- **minimally dense** if every 4-subset of $X$ is the leaf set of exactly one qnet in $\mathcal{F}$;
- **consistent** if any two qnets of $\mathcal{F}$ induce isomorphic networks on every common 3-subset.

Write $\mathcal{F}(N) = \{N|_A : A \subseteq X, |A| = 4\}$. Write $\mathcal{F} \vdash F$ if every binary level-1 network that displays $\mathcal{F}$ also displays the qnet $F$. The three two-qnet inference rules (CL1)–(CL3) each infer one qnet from two qnets: (CL1) is $\{a \ast b \,|\, c \diamond d,\ b \diamond c \,|\, d \circ e\} \vdash a \ast b \,|\, c \diamond e$ for all $\ast, \diamond, \circ \in \{\ominus, \oplus\}$, and (CL2), (CL3) are two further rules of this kind; together they mix tree-like quartet inference with inference of cyclic orders. Each rule is sound: every binary level-1 network displaying the two premises displays the conclusion. $\mathrm{cl}_2(\mathcal{F})$ is the closure of $\mathcal{F}$ under (CL1)–(CL3), the qnet system obtained from $\mathcal{F}$ by repeatedly applying the rules until the sequence of sets so obtained stabilizes.

**Theorem.** Let $\mathcal{F}$ be minimally dense and consistent with $|X| \ge 5$. The following are equivalent: (1) $\mathcal{F} = \mathcal{F}(N)$ for a (necessarily unique) binary level-1 network $N$; (2) $\mathrm{cl}_2(\mathcal{F}) = \mathcal{F}$; (3) every 3-element subset of $\mathcal{F}$ is displayed by some binary level-1 network on $X$.

## Expansion

This theorem says that level-1 networks, like trees, are certified by local checks: closure under the rules adds nothing exactly when the system is already realized, and realizability of all triples of qnets suffices.

## Sources

- K. T. Huber, V. Moulton, C. Semple, T. Wu, "Quarnet inference rules for level-1 networks", Bulletin of Mathematical Biology (2018), Theorem 4, <https://doi.org/10.1007/s11538-018-0450-2> (PMC6061523).
