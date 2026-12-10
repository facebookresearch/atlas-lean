# Reeder–Giegerich candidate dominance lemma

This page concerns the canonical pseudoknot case of the Reeder–Giegerich folding recursion. It asks which positions $i'$ of the inner pair must be examined when computing the best canonical pseudoknot, by comparing such positions through a notion of dominance.

In the Reeder–Giegerich algorithm for a sequence $S$ of length $n$, with bases $S_1, \dots, S_n$, $W(i,j)$ is the minimum free energy of a structure on $S_i \cdots S_j$ and $K(i,j)$ the best **canonical pseudoknot** spanning $i..j$: two crossing helices with outer pairs $(i,i')$ and $(j',j)$, $i < j' < i' < j$, each stacked to its maximal length $d_{i,i'}$, $d_{j',j}$. Here $d_{x,y}$ is the number of base pairs in the longest stem $(x,y), (x+1,y-1), \dots$ in which every pair is a valid Watson–Crick pair. Assume the pseudoknot energy depends only on the left ends of its pairs, $\mathrm{PKE}(i, d_{i,i'}, i', j', d_{j',j}, j)$, the energy of the two crossing stems. Then

$$K(i,j) = \min_{i', j'} \mathrm{score}(i,j',i',j),$$

$$\mathrm{score}(i,j',i',j) = \mathrm{PKE}(\cdot) + W(i + d_{i,i'}, j'-1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i'+1, j - d_{j',j}),$$

where $\mathrm{PKE}(\cdot)$ stands for $\mathrm{PKE}(i, d_{i,i'}, i', j', d_{j',j}, j)$.

For $i < j' < i'_1 < i'_2$, say $i'_1$ **dominates** $i'_2$ with respect to $(i, j', d_{j',j})$ if

$$\mathrm{score}_{i'_2}(i,j',i'_2) \ge \mathrm{score}_{i'_2}(i,j',i'_1),$$

where $\mathrm{score}_{c}(i,j',i')$ is $\mathrm{score}(i,j',i',j)$, computed with the given stem length $d_{j',j}$, with its last term $W(i'+1, j - d_{j',j})$ replaced by $W(i'+1, c)$, which is empty (energy $0$) for $i' = c$. A non-dominated $i'$ is a **candidate**. For fixed $i$, $j'$ and stem length $d = d_{j',j}$, $L_i(j', d)$ is the list of the candidates $i'$ with respect to $(i, j', d)$ among the positions $i'$ tested so far.

**Lemma.** If $i'_1$ dominates $i'_2$ with respect to $(i,j',d_{j',j})$, then $\mathrm{score}(i,j',i'_1,j) \le \mathrm{score}(i,j',i'_2,j)$ for every $j$. Hence the minimum defining $K(i,j)$ may be restricted to candidates, maintained in lists $L_i(j', d_{j',j})$ while $j$ increases.

## Depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)

## Proof depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)

## Expansion

Add $W(i'_2 + 1, j - d_{j',j})$ to both sides of the domination inequality. The right side then contains $W(i'_1 + 1, i'_2) + W(i'_2 + 1, j - d_{j',j})$, which is at least $W(i'_1 + 1, j - d_{j',j})$ by the triangle inequality $W(x,y) + W(y+1,z) \ge W(x,z)$ (concatenating optimal substructures is a feasible structure on $x..z$; the source's proof of the lemma prints this inequality with $\le$, a slip, since $W$ is a minimum free energy and its own argument gives $\ge$). This is the same mechanism as sparsified pseudoknot-free folding, adapted so that dominance is decided once per $(i, j', d_{j',j})$ and reused for all $j$.

## Sources

- M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, "Sparsification of RNA structure prediction including pseudoknots", Algorithms for Molecular Biology 5 (2010), 39, Definition 1 (R&G candidate) and Lemma 1 (R&G sparsification), <https://doi.org/10.1186/1748-7188-5-39>, PMCID: PMC3161351.
