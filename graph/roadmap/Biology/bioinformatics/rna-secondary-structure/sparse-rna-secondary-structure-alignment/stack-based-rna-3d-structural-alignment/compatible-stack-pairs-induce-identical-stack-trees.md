# Compatible stack pairs induce identical stack trees

**Stacks.** A $k$-stack, $k \ge 1$, with outermost base pair $(\ell, r)$ consists of the $k$ stacked base pairs $(\ell + t, r - t)$, $0 \le t < k$, and is a stack of a secondary structure when all of them are base pairs of the structure. In a pseudoknot-free secondary structure, a helix of $l \ge k$ stacked base pairs, an $l$-stack of the structure, contains exactly $l - k + 1$ $k$-stacks, those whose base pairs all belong to the helix. Given two RNAs $A$ and $B$ with pseudoknot-free secondary structures, a **stack pair** $s_i = (q_i^A, q_i^B)$ consists of a stack of $A$ and a stack of $B$.

**Relations and tree model.** A stack $q$ with outermost pair $(\ell, r)$ and $k$ base pairs encloses a stack $q'$ with outermost pair $(\ell', r')$, written $q \prec_E q'$, when the innermost pair $(\ell + k - 1, r - k + 1)$ of $q$ encloses $(\ell', r')$: $\ell + k - 1 < \ell'$ and $r' < r - k + 1$; and $q$ lies before $q'$, written $q \prec_J q'$, when $r < \ell'$. Two stacks $q, q'$ of one pseudoknot-free structure that share no base pair (non-overlapping stacks) are related either by enclosure ($q \prec_E q'$ or $q' \prec_E q$) or by juxtaposition ($q \prec_J q'$ or $q' \prec_J q$); both relations are strict partial orders on the stacks of the structure. A finite set of pairwise non-overlapping stacks of such a structure forms an ordered tree: a pseudo stack is the root, each stack of the set is a child of exactly one node, of the root when no stack of the set encloses it and otherwise of the one stack of the set that directly encloses it (encloses it with no stack of the set in between), and the children of every node are ordered by $\prec_J$. Two stack pairs $s_i, s_j$ are **compatible** if $q_i^A \, R \, q_j^A$ and $q_i^B \, R \, q_j^B$ hold for the same relation $R \in \{\prec_E, \succ_E, \prec_J, \succ_J\}$.

**Lemma 1.** For a non-empty finite set of stack pairs in which every two pairs are compatible, the corresponding sets of stacks of $A$ and of $B$ have the same ordered tree structure: with each stack labelled by its pair, the two ordered trees are equal.

## Remarks

The source states Lemma 1 for e-stack pairs, which it defines as follows. Given two RNAs $A$ and $B$, a $k$-stack of $A$ and one of $B$ are 3D-conserved when the RMSD of their backbone coordinates after optimal (Kabsch) superposition is below a cutoff $r_c$; diagonal runs of conserved $k$-stack pairs are merged into maximal **e-stack pairs** $s_i = (q_i^A, q_i^B)$.

**Consequence.** Build the compatibility graph whose vertices are e-stack pairs, with an edge when two pairs are compatible and also share a similar rigid transformation (the RMSD of their concatenated coordinates is below the cutoff). Any clique is a consistent consensus of stacks with isomorphic trees in the two molecules; a maximum clique is taken as the conserved helical core. The core splits the remaining sequence into matched hairpin, internal and multi-loops, which are aligned pairwise by an affine-gap dynamic program using the superposition of the core.

## Expansion

The proof is by induction on tree depth. If a stack $q_j^A$ were a child of $q_i^A$ while $q_j^B$ were not a child of $q_i^B$, then $q_j^B$ would lie in the subtree of some child of $q_i^B$, so it would have more enclosing stacks than its partner, and some pair of stack pairs would disagree on enclosure, contradicting pairwise compatibility. Hence children correspond to children, and their order agrees because juxtaposition is also preserved. Pairwise compatibility therefore guarantees a globally consistent, order-preserving correspondence of helices, which is why a clique (a pairwise condition) suffices.

## Sources

- P. Ge, S. Zhang, "STAR3D: a stack-based RNA 3D structural alignment tool", Nucleic Acids Research 43(20) (2015) e137, Materials and Methods (k-stacks, e-stacks, tree model of stacks, Lemma 1, compatible graph, loop alignment), <https://doi.org/10.1093/nar/gkv697> (PMC4787758).
