# Sparsified Reeder–Giegerich time and space

This page concerns the cost of the sparsified Reeder–Giegerich algorithm, which folds an RNA sequence with canonical pseudoknots while minimizing only over candidate inner pair positions. It asks how its running time and memory compare with those of the original algorithm.

In the Reeder–Giegerich algorithm for a sequence $S$ of length $n$, with bases $S_1, \dots, S_n$, $W(i,j)$ is the minimum free energy of a structure on $S_i \cdots S_j$ and $K(i,j)$ the best **canonical pseudoknot** spanning $i..j$: two crossing helices with outer pairs $(i,i')$ and $(j',j)$, $i < j' < i' < j$, each stacked to its maximal length $d_{i,i'}$, $d_{j',j}$. Here $d_{x,y}$ is the number of base pairs in the longest stem $(x,y), (x+1,y-1), \dots$ in which every pair is a valid Watson–Crick pair. Assume the pseudoknot energy depends only on the left ends of its pairs, $\mathrm{PKE}(i, d_{i,i'}, i', j', d_{j',j}, j)$. Then

$$K(i,j) = \min_{i', j'} \mathrm{score}(i,j',i',j),$$

$$\mathrm{score}(i,j',i',j) = \mathrm{PKE}(\cdot) + W(i + d_{i,i'}, j'-1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i'+1, j - d_{j',j}),$$

where $\mathrm{PKE}(\cdot)$ stands for $\mathrm{PKE}(i, d_{i,i'}, i', j', d_{j',j}, j)$. The original algorithm takes this minimum over all $i'$ and $j'$ and runs in $O(n^4)$ time and $O(n^2)$ space.

The sparsified algorithm takes the minimum only over candidates, as in [Reeder–Giegerich candidate dominance lemma](reeder-giegerich-candidate-dominance-lemma.md): a position $i'$ is a candidate with respect to $(i, j', d)$ when no position between $j'$ and $i'$ dominates it. For fixed $i$, a position $j'$ and a stem length $d$, $L_i(j', d)$ is the list of these candidates, and $|L_i(j', d)|$ is the number of its entries. In the formula below, $\sum_{j', d}$ is the sum over all positions $j'$ and all stem lengths $d$ that have a list for this $i$, and $\max_i$ is the maximum of that sum over all start positions $i$ with $1 \le i \le n$.

**Theorem.** The sparsified algorithm runs in $O(n^3 L)$ time instead of $O(n^4)$, where $L = \max_i \sum_{j', d} |L_i(j', d)|$ is the largest total size of the candidate lists of one $i$, and keeps $O(n^2)$ space by storing lists only for small stem lengths.

**Remark (source slip).** The source's complexity analysis adds "Obviously, $L \le n$". This does not hold: in its pseudo-code the first $i'$ tested for a list $L_i(j', d)$ always enters it, and for $S = G^mC^m$ ($n = 2m$) and $i = 1$ every pair $(j', d)$ with $2 \le j' \le m$ and $1 \le d \le m - j' + 1$ occurs with a non-empty range of tested $i'$, so $L \ge m(m-1)/2$. No bound on $L$ in terms of $n$ is claimed here.

## Depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)
- [Reeder–Giegerich candidate dominance lemma](reeder-giegerich-candidate-dominance-lemma.md)

## Proof depends on

- [Reeder–Giegerich candidate dominance lemma](reeder-giegerich-candidate-dominance-lemma.md)

## Expansion

Empirically the sparsified implementation is two to four times faster on realistic lengths, with the speedup growing roughly linearly in $n$.

## Sources

- M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, "Sparsification of RNA structure prediction including pseudoknots", Algorithms for Molecular Biology 5 (2010), 39, section "Sparsification of the Reeder and Giegerich algorithm", Complexity Analysis, <https://doi.org/10.1186/1748-7188-5-39>, PMCID: PMC3161351.
