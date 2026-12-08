# Direct optimization cost is feasible

Direct optimization (DO) is a heuristic for the tree alignment problem. It adds up RAG edit distances during a post-order traversal of the tree. This page asks whether the cost that DO returns is the cost of a real assignment of sequences to all vertices of the tree, when the indel cost is linear.

**Tree alignment problem.** Given a rooted binary tree $T = (V,E)$, an alphabet $\Sigma$ containing an indel symbol, a distance $d$ on $\Sigma$, and sequences $\chi(v) \in \Sigma^*$ at the leaves, find an extension $\chi'$ of $\chi$ to all vertices minimizing $\sum_{(u,v)\in E} e(\chi'(u),\chi'(v))$, where $e$ is the (Needleman–Wunsch) edit distance

$$e(A_{1..i},B_{1..j}) = \min\{e(A_{1..i-1},B_{1..j-1}) + d(A_i,B_j),\ e(A_{1..i-1},B_{1..j}) + d(A_i,\text{indel}),\ e(A_{1..i},B_{1..j-1}) + d(B_j,\text{indel})\}.$$

The minimum is the optimal tree alignment cost. An assignment $\chi' : V \to \Sigma^*$ agrees with $\chi$ on the leaves (is compatible with $\chi$) if $\chi'(v) = \chi(v)$ for every leaf $v$.

**Reduced alignment graphs.** Let $\Sigma_P = \mathcal P(\Sigma)\setminus\{\emptyset\}$. A reduced alignment graph (RAG) is a string $A \in \Sigma_P^*$. It contains every sequence obtained by choosing one element from each set and deleting indels. With $d_P(X,Y) = \min_{x\in X, y\in Y} d(x,y)$, the RAG edit distance $e_P$ is the recursion above with $d$ replaced by $d_P$. For aligned RAGs $A,B$ of equal length, the median RAG is $m_P(A,B) = \langle m(A_i,B_i)\rangle_i$, where $m(X,Y)$ is the set of elements of $X$ and $Y$ realizing $d_P(X,Y)$. Assume a linear indel cost: $d(x,\text{indel}) = b$ for all $x \ne \text{indel}$.

**Direct optimization.** Direct optimization assigns to each leaf $v$ its leaf sequence $S(v)$, read as the RAG $\langle\{\chi(v)_i\}\rangle_i$ of singletons. It assigns $S(v) = m_P(U,W)$ to an internal vertex $v$ with children $u,w$, where $U,W$ is an optimal alignment of $S(u),S(w)$: the two rows of equal length, with gaps written as $\{\text{indel}\}$, of an alignment that realizes $e_P(S(u),S(w))$. It returns $\mathrm{DO}(T,\chi) = \sum_{v \text{ internal}} e_P(S(u),S(w))$, where $u,w$ are the children of $v$.

**Theorem.** There is an assignment $\chi'$ agreeing with $\chi$ on the leaves such that

$$\mathrm{DO}(T,\chi) = \sum_{(u,v)\in E} e(\chi'(u),\chi'(v)),$$

so the returned cost is an upper bound on the optimal tree alignment cost.

## Depends on

- [The Needleman–Wunsch recurrence](../../../../bioinformatics/sequence-alignment/pairwise-sequence-alignment/nw-score-eq.md)

## Proof depends on

- [Median property of the median RAG](median-property-of-the-median-rag.md)

## Expansion

Feasibility is shown by a pre-order backtrack: pick any sequence in the root's RAG, then at each child pick a contained sequence closest to the parent's choice. Lemma 2 guarantees that whatever was chosen at the parent, the children's choices realize exactly the cost $e_P$ charged at that vertex, so the charges add up to the cost of a concrete assignment.

## Sources

- A. Varón, W. C. Wheeler, "The tree alignment problem", BMC Bioinformatics 13:293 (2012), Theorem 1, <https://doi.org/10.1186/1471-2105-13-293>, PMCID PMC3605350.
