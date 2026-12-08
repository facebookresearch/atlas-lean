# Dominance lemma for R&G pseudoknot candidates

This page is about the Reeder–Giegerich recursion for canonical pseudoknots. It asks which values of the inner end $i'$ of the first stem can be left out of the minimum that defines $K(i,j)$. The test compares two such values, and it is decided without fixing the right end $j$.

In the Reeder–Giegerich algorithm for a sequence $S$ of length $n$, $W(i,j)$ is the minimum free energy of a structure on $S_i \cdots S_j$ and $K(i,j)$ the best **canonical pseudoknot** spanning $i..j$: two crossing helices with outer pairs $(i,i')$ and $(j',j)$, $i < j' < i' < j$, each stacked to its maximal length $d_{i,i'}$, $d_{j',j}$. Here the maximal stacking length $d_{x,y}$ is the largest $d$ such that $(x,y), (x+1,y-1), \dots, (x+d-1,y-d+1)$ are all valid Watson–Crick base pairs. Assume the pseudoknot energy depends only on the left ends of its pairs. It is then a function $\mathrm{PKE}(i, d_{i,i'}, j', d_{j',j})$ of the left ends $i$, $j'$ of the outer pairs and of the two stacking lengths. Then

$$K(i,j) = \min_{i', j'} \mathrm{score}(i,j',i',j),$$

$$\mathrm{score}(i,j',i',j) = \mathrm{PKE}(i, d_{i,i'}, j', d_{j',j}) + W(i + d_{i,i'}, j'-1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i'+1, j - d_{j',j}).$$

For a position $c \ge i'$, $\mathrm{score}_{c}(i,j',i')$ replaces the last term by $W(i'+1, c)$. That term is empty and contributes $0$ when $i' = c$:

$$\mathrm{score}_{c}(i,j',i') = \mathrm{PKE}(i, d_{i,i'}, j', d_{j',j}) + W(i + d_{i,i'}, j'-1) + W(j' + d_{j',j}, i' - d_{i,i'}) + W(i'+1, c).$$

**Candidates.** For $i < j' < i'_1 < i'_2$ and $d_{j',j} \le i'_1 - j'$, say $i'_1$ **dominates** $i'_2$ with respect to $(i, j', d_{j',j})$ if

$$\mathrm{score}_{i'_2}(i,j',i'_2) \ge \mathrm{score}_{i'_2}(i,j',i'_1).$$

A non-dominated $i'$ is a **candidate**.

**Lemma.** If $i'_1$ dominates $i'_2$ with respect to $(i,j',d_{j',j})$, then $\mathrm{score}(i,j',i'_1,j) \le \mathrm{score}(i,j',i'_2,j)$ for every $j$. Hence the minimum defining $K(i,j)$ may be restricted to candidates.

## Depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)

## Proof depends on

- [Zuker minimum free energy](../../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md)

## Expansion

Add $W(i'_2 + 1, j - d_{j',j})$ to both sides of the domination inequality. The right side then contains $W(i'_1 + 1, i'_2) + W(i'_2 + 1, j - d_{j',j})$, which is at least $W(i'_1 + 1, j - d_{j',j})$ by the triangle inequality $W(x,y) + W(y+1,z) \ge W(x,z)$ (concatenating optimal substructures is a feasible structure on $x..z$; the source's proof of the lemma prints this inequality with $\le$, a slip, since $W$ is a minimum free energy and its own argument gives $\ge$). This is the same mechanism as sparsified pseudoknot-free folding, adapted so that dominance is decided once per $(i, j', d_{j',j})$ and reused for all $j$.

## Sources

- M. Möhl, R. Salari, S. Will, R. Backofen and S. C. Sahinalp, "Sparsification of RNA structure prediction including pseudoknots", Algorithms for Molecular Biology 5 (2010), 39, Definition 1 (R&G candidate) and Lemma 1 (R&G sparsification), <https://doi.org/10.1186/1748-7188-5-39>, PMCID: PMC3161351.
