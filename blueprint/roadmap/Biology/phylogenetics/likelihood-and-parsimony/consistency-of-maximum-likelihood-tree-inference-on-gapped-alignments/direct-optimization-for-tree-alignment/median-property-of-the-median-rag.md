# Median property of the median RAG

Direct optimization gives each internal vertex a median RAG, built from an optimal alignment of the RAGs of its two children. This page states how each sequence in a median RAG relates, in edit distance, to sequences in the two aligned RAGs, when the indel cost is linear.

**Edit distance.** Let $\Sigma$ be an alphabet containing an indel symbol, and let $d$ be a distance on $\Sigma$ (so $d(x,x) = 0$ for every $x$). The (Needleman–Wunsch) edit distance $e$ of two sequences is

$$e(A_{1..i},B_{1..j}) = \min\{e(A_{1..i-1},B_{1..j-1}) + d(A_i,B_j),\ e(A_{1..i-1},B_{1..j}) + d(A_i,\text{indel}),\ e(A_{1..i},B_{1..j-1}) + d(B_j,\text{indel})\},$$

with base cases $e(\langle\rangle,\langle\rangle) = 0$ and $e(\langle\rangle,A) = e(A,\langle\rangle) = \sum_{1\le i\le |A|} d(A_i,\text{indel})$.

**Reduced alignment graphs.** Let $\Sigma_P = \mathcal P(\Sigma)\setminus\{\emptyset\}$ be the set of nonempty subsets of $\Sigma$. A reduced alignment graph (RAG) is a string $A \in \Sigma_P^*$. It contains every sequence obtained by choosing one element from each set and deleting indels. With $d_P(X,Y) = \min_{x\in X, y\in Y} d(x,y)$, the RAG edit distance $e_P$ is the recursion above with $d$ replaced by $d_P$ and the indel symbol replaced by the set $\{\text{indel}\}$.

**Optimally aligned RAGs.** Two RAGs $A,B$ are aligned when they have equal length $|A| = |B|$ and their column-by-column alignment realizes their RAG edit distance, that is $\sum_{i} d_P(A_i,B_i) = e_P(A,B)$. For example, the two rows of an alignment that realizes $e_P$ of two RAGs, with gaps written as $\{\text{indel}\}$, are aligned. Equal length alone is not enough.

**Median RAG.** For aligned RAGs $A,B$, the median RAG is $m_P(A,B) = \langle m(A_i,B_i)\rangle_i$, where $m(X,Y)$ is the set of elements of $X$ and $Y$ realizing $d_P(X,Y)$. Assume a linear indel cost: $d(x,\text{indel}) = b$ for all $x \ne \text{indel}$.

**Lemma.** Under a linear indel cost, let $A,B$ be aligned RAGs, so that $|A| = |B|$ and $\sum_i d_P(A_i,B_i) = e_P(A,B)$. If $C = m_P(A,B)$, then for every sequence $X$ in $C$ there are $Y$ in $A$ and $Z$ in $B$ with $e_P(A,B) = e(Y,Z) = e(X,Y) + e(X,Z)$.

## Depends on

- [The Needleman–Wunsch recurrence](../../../../bioinformatics/sequence-alignment/pairwise-sequence-alignment/nw-score-eq.md)

## Proof depends on

- [RAG edit distance is realized by sequences](rag-edit-distance-is-realized-by-sequences.md)

## Sources

- A. Varón, W. C. Wheeler, "The tree alignment problem", BMC Bioinformatics 13:293 (2012), Lemma 2, <https://doi.org/10.1186/1471-2105-13-293>, PMCID PMC3605350.
