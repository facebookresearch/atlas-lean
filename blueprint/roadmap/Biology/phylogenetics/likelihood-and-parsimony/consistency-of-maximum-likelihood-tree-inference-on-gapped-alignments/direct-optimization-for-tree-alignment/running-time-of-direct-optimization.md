# Running time of direct optimization

Direct optimization (DO) is used for very large phylogenetic data sets because it is fast. This page states the time that DO takes, in terms of the size of the tree, the length of the sequences and the size of the alphabet.

**Setting.** Let $T = (V,E)$ be a rooted binary tree, let $\Sigma$ be an alphabet containing an indel symbol, let $d$ be a distance on $\Sigma$, and let $\chi(v) \in \Sigma^*$ be the sequences at the leaves. Let $\Sigma_P = \mathcal P(\Sigma)\setminus\{\emptyset\}$. A reduced alignment graph (RAG) is a string in $\Sigma_P^*$. With $d_P(X,Y) = \min_{x\in X, y\in Y} d(x,y)$, the RAG edit distance $e_P$ is the (Needleman–Wunsch) edit-distance recursion with $d$ replaced by $d_P$. For aligned RAGs $A,B$ of equal length, the median RAG is $m_P(A,B) = \langle m(A_i,B_i)\rangle_i$, where $m(X,Y)$ is the set of elements of $X$ and $Y$ realizing $d_P(X,Y)$.

**Direct optimization.** Direct optimization assigns to each leaf $v$ its leaf sequence $S(v)$, and $S(v) = m_P(U,W)$ to an internal vertex with children $u,w$, where $U,W$ is an optimal alignment of $S(u),S(w)$, and returns $\mathrm{DO}(T,\chi) = \sum_{v \text{ internal}} e_P(S(u),S(w))$. The alphabet is small when $d_P$ and $m$ on $\Sigma_P$ can be precomputed in a lookup table, as for DNA (four nucleotides and an indel).

**Proposition.** Consider direct optimization on the tree $T = (V,E)$ with leaf sequences over $\Sigma$. It runs in $O(n^2|V|)$ time for small alphabets ($O(n^2|V||\Sigma|)$ otherwise), with $n$ the maximum sequence length.

## Depends on

- [The Needleman–Wunsch recurrence](../../../../bioinformatics/sequence-alignment/pairwise-sequence-alignment/nw-score-eq.md)

## Proof depends on

- [RAG edit distance is realized by sequences](rag-edit-distance-is-realized-by-sequences.md)

## Sources

- A. Varón, W. C. Wheeler, "The tree alignment problem", BMC Bioinformatics 13:293 (2012), section Related Work, <https://doi.org/10.1186/1471-2105-13-293>, PMCID PMC3605350.
