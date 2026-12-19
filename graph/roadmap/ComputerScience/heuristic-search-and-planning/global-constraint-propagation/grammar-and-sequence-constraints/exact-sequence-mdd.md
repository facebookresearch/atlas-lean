# An exact Boolean-status MDD for SEQUENCE

The SEQUENCE constraint has an exact decision diagram obtained by remembering a bounded suffix of the Boolean membership statuses. Its width is at most $2^q$, and unfolding it over $n$ variables uses $O(n2^q)$ nodes and arcs.

Use [AMONG and SEQUENCE](sequence-constraint.md) and [ordered MDDs](mdd-consistency.md). Let $X=(x_1,\ldots,x_n)$ have finite domains $D_i$, let $S$ be a set of values, and let $1\le q\le n$ and $0\le l\le u\le q$. Write $b_i=[x_i\in S]$ and $B_i=\{[a\in S]:a\in D_i\}\subseteq\{0,1\}$. A status word is allowed when $b_i\in B_i$ and every window of $q$ consecutive statuses has at least $l$ and at most $u$ ones.

## Construction

For a binary word $s$, write $|s|_1$ for its number of ones. Before the first full window, a state is a prefix $s$ of length $i<q$ satisfying

$$
\max(0,l-(q-i))\le |s|_1\le \min(i,u).
$$

The initial state is the empty word. An initial transition appends $0$ or $1$ whenever the resulting prefix is a state. States of length $q$ are the words with $l\le |s|_1\le u$. From a full state $s=s_1\cdots s_q$, reading $b$ shifts to $s_2\cdots s_qb$ if its number of ones is in $[l,u]$. Equivalently, with $k=|s|_1$:

- a $0$ transition is allowed when $s_1=0$ or $k>l$;
- a $1$ transition is allowed when $s_1=1$ or $k<u$.

All states are accepting. Unfold this automaton for exactly $n$ readings, keep at step $i$ only labels in $B_i$, and merge the accepting states after the last reading into one terminal. Remove the arcs, and the nodes other than the root and the terminal, that lie on no root-to-terminal path. This is a diagram on the Boolean statuses; its labels are not the original values of the $x_i$.

## Theorem

The diagram represents exactly the allowed status words. Thus an original assignment satisfies $\mathrm{SEQUENCE}(X,q,l,u,S)$ exactly when its membership-status word labels a path in this diagram. Each layer has at most $2^q$ states, each nonterminal state has at most two outgoing arcs, and the unfolded diagram has $O(n2^q)$ nodes and arcs. Empty domains or inconsistent window restrictions give no accepting path.

## Depends on

- [AMONG and SEQUENCE constraints](sequence-constraint.md): parameters, domains and membership statuses.
- [MDD consistency](mdd-consistency.md): ordered decision diagrams and represented paths.
- [GRAMMAR and REGULAR constraints](grammar-constraint.md): deterministic automata and acceptance.

## Proof depends on

- [AMONG and SEQUENCE constraints](sequence-constraint.md): the Boolean membership encoding.
- [Generalized arc consistency of REGULAR by a layered graph](regular-constraint-gac-by-layered-graph.md): correspondence between accepted words and paths in the unfolded automaton.

## Sources

- W.-J. van Hoeve, G. Pesant, L.-M. Rousseau and A. Sabharwal, *New filtering algorithms for combinations of among constraints*, Constraints 14(2) (2009), 273–292, [doi:10.1007/s10601-008-9067-7](https://doi.org/10.1007/s10601-008-9067-7). The authors' [copy](https://www.andrew.cmu.edu/user/vanhoeve/papers/new_filtering.pdf), §2.2, p. 5 (membership encoding), and §4, pp. 8–9 (prefix and full-window states, transitions, acceptance and the $O(n2^q)$ unfolded graph).
- D. Bergman, A. A. Cire and W.-J. van Hoeve, *MDD propagation for sequence constraints*, Journal of Artificial Intelligence Research 50 (2014), 697–722, [doi:10.1613/jair.4199](https://doi.org/10.1613/jair.4199), §4, pp. 704–705, and Corollary 1, p. 707. The construction above uses the full-window states of van Hoeve et al.
