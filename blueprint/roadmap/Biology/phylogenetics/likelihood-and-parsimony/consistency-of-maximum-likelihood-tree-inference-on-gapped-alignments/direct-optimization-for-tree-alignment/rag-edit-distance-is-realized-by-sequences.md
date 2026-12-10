# RAG edit distance is realized by sequences

A reduced alignment graph (RAG) stores a set of sequences as one string over an extended alphabet. Direct optimization aligns RAGs instead of single sequences. This page asks whether the RAG edit distance of two RAGs is the edit distance of a real pair of sequences that they contain, and how fast such a pair can be found.

**Edit distance.** Let $\Sigma$ be an alphabet containing an indel symbol, and let $d$ be a distance on $\Sigma$. The (Needleman–Wunsch) edit distance $e$ of two sequences is

$$e(A_{1..i},B_{1..j}) = \min\{e(A_{1..i-1},B_{1..j-1}) + d(A_i,B_j),\ e(A_{1..i-1},B_{1..j}) + d(A_i,\text{indel}),\ e(A_{1..i},B_{1..j-1}) + d(B_j,\text{indel})\},$$

with base cases $e(\langle\rangle,\langle\rangle) = 0$ and $e(\langle\rangle,A) = e(A,\langle\rangle) = \sum_{1\le i\le |A|} d(A_i,\text{indel})$.

**Reduced alignment graphs.** Let $\Sigma_P = \mathcal P(\Sigma)\setminus\{\emptyset\}$ be the set of nonempty subsets of $\Sigma$. A reduced alignment graph (RAG) is a string $A \in \Sigma_P^*$. It contains every sequence obtained by choosing one element from each set and deleting indels. With $d_P(X,Y) = \min_{x\in X, y\in Y} d(x,y)$, the RAG edit distance $e_P$ is the recursion above with $d$ replaced by $d_P$ and the indel symbol replaced by the set $\{\text{indel}\}$. Let $n$ be the larger of the lengths of $A$ and $B$.

**Lemma.** For RAGs $A,B$ there are sequences $U$ in $A$ and $V$ in $B$ with $e_P(A,B) = e(U,V)$, found by backtracking in $O(n^2)$ time.

## Depends on

- [The Needleman–Wunsch recurrence](../../../../bioinformatics/sequence-alignment/pairwise-sequence-alignment/nw-score-eq.md)

## Proof depends on

- [The Needleman–Wunsch recurrence](../../../../bioinformatics/sequence-alignment/pairwise-sequence-alignment/nw-score-eq.md)

## Sources

- A. Varón, W. C. Wheeler, "The tree alignment problem", BMC Bioinformatics 13:293 (2012), Lemma 1, <https://doi.org/10.1186/1471-2105-13-293>, PMCID PMC3605350.
