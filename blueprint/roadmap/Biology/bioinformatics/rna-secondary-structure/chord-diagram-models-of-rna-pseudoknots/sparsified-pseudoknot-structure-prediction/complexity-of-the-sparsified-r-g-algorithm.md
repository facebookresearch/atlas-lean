# Complexity of the sparsified R&G algorithm

This page is about the time and memory cost of the Reeder–Giegerich algorithm for minimum free energy folding with canonical pseudoknots. It covers the variant where the minimum that defines $K(i,j)$ runs only over candidates kept in lists, and compares that cost with the unsparsified recursion.

In the Reeder–Giegerich algorithm for a sequence $S$ of length $n$, $W(i,j)$ is the minimum free energy of a structure on $S_i \cdots S_j$ and $K(i,j)$ the best **canonical pseudoknot** spanning $i..j$: two crossing helices with outer pairs $(i,i')$ and $(j',j)$, $i < j' < i' < j$, each stacked to its maximal length $d_{i,i'}$, $d_{j',j}$. Here the maximal stacking length $d_{x,y}$ is the largest $d$ such that $(x,y), (x+1,y-1), \dots, (x+d-1,y-d+1)$ are all valid Watson–Crick base pairs. Assume the pseudoknot energy depends only on the left ends of its pairs. It is then a function $\mathrm{PKE}(i, d_{i,i'}, j', d_{j',j})$ of the left ends $i$, $j'$ of the outer pairs and of the two stacking lengths. Then

$$K(i,j) = \min_{i', j'} \mathrm{score}(i,j',i',j),$$

$$\mathrm{score}(i,j',i',j) = \mathrm{PKE}(i, d_{i,i'}, j', d_{j',j}) + W(i + d_{i,i'}, j'-1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i'+1, j - d_{j',j}).$$

Let $\mathrm{score}_{c}(i,j',i')$ be $\mathrm{score}(i,j',i',j)$ with the last term replaced by $W(i'+1, c)$. That term is empty when $i' = c$. An $i'$ is a **candidate** with respect to $(i, j', d_{j',j})$ when no $i'_1$ dominates it. Here $i'_1$, with $j' < i'_1 < i'$ and $d_{j',j} \le i'_1 - j'$, dominates $i'$ when $\mathrm{score}_{i'}(i,j',i') \ge \mathrm{score}_{i'}(i,j',i'_1)$. By [Dominance lemma for R&G pseudoknot candidates](dominance-lemma-for-r-g-pseudoknot-candidates.md), the minimum defining $K(i,j)$ may be restricted to candidates, maintained in lists $L_i(j', d_{j',j})$ while $j$ increases. For a fixed $i$, the list $L_i(j', d)$ holds the candidates with respect to $(i, j', d)$ found so far. Only the lists of one $i$ are kept in memory at a time. A list is stored only when $d \le k$, for a small constant $k > 0$. For larger stacking lengths, every $i'$ is considered.

**Theorem.** The sparsified algorithm runs in $O(n^3 L)$ time instead of $O(n^4)$, where $L = \max_i \sum_{j', d} |L_i(j', d)|$ is the largest total size of the candidate lists of one $i$, and keeps $O(n^2)$ space by storing lists only for small stem lengths.

**Remark (source slip).** The source's complexity analysis adds "Obviously, $L \le n$". This does not hold: in its pseudo-code the first $i'$ tested for a list $L_i(j', d)$ always enters it, and for $S = G^mC^m$ ($n = 2m$) and $i = 1$ every pair $(j', d)$ with $2 \le j' \le m$ and $1 \le d \le m - j' + 1$ occurs with a non-empty range of tested $i'$, so $L \ge m(m-1)/2$. No bound on $L$ in terms of $n$ is claimed here.

## Depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)
- [Dominance lemma for R&G pseudoknot candidates](dominance-lemma-for-r-g-pseudoknot-candidates.md)

## Proof depends on

- [Dominance lemma for R&G pseudoknot candidates](dominance-lemma-for-r-g-pseudoknot-candidates.md)

## Expansion

Empirically the sparsified implementation is two to four times faster on realistic lengths, with the speedup growing roughly linearly in $n$.

## Sources

- M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, "Sparsification of RNA structure prediction including pseudoknots", Algorithms for Molecular Biology 5 (2010), 39, section "Sparsification of the Reeder and Giegerich algorithm", subsection "Complexity Analysis", <https://doi.org/10.1186/1748-7188-5-39>, PMCID: PMC3161351.
