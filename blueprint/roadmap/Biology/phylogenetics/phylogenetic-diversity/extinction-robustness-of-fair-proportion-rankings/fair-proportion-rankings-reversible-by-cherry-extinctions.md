# Fair Proportion rankings reversible by cherry extinctions

**Setting.** Let $T$ be a rooted binary phylogenetic $X$-tree, $|X|=n$, with strictly positive edge lengths $\lambda_e$. The *Fair Proportion index* of a leaf $x$ is

$$FP_T(x)=\sum_{e\in P(T;\rho,x)}\frac{\lambda_e}{D_e},$$

where $P(T;\rho,x)$ is the root-to-$x$ path and $D_e$ the number of leaves below $e$; so $\sum_xFP_T(x)=\sum_e\lambda_e$, the phylogenetic diversity of $X$. A *cherry* is a pair of leaves with a common parent; $c_T$ is the number of cherries. For $X'\subset X$, $\widetilde T=T_{X\setminus X'}$ is the induced subtree (merging edge lengths). The ranking $\pi_T$ of $X$ by $FP_T$ is *strict* if $FP_T$ is injective, and *reversible* with respect to $X'$ if the ranking of $\widetilde X=X\setminus X'$ by $FP_{\widetilde T}$ is exactly the opposite of its ranking by $FP_T$.

**Theorem.**
1. (Necessity) If $|X|\ge3$ and $\pi_T$ is strict and reversible with respect to $X'$, then $X'$ contains at least one leaf of every cherry of $T$.
2. (Sufficiency) Let $n\ge2$ and let $\widetilde T$ be obtained from $T$ by deleting one leaf from each cherry. Then there are strictly positive edge lengths for $T$ for which $\pi_T$ is strict and reversible with respect to $\widetilde T$; moreover the leaf with highest $FP_T$ survives in $\widetilde T$ (where it becomes lowest), and the leaf with lowest $FP_T$ is deleted. Thus $FP_T(x_1)>\dots>FP_T(x_n)$ while the $n-c_T$ survivors satisfy $FP_{\widetilde T}(x_1)<FP_{\widetilde T}(\tilde x_2)<\dots<FP_{\widetilde T}(\tilde x_{n-c_T})$.
3. (Caterpillars) For every $n\ge2$ the caterpillar tree has edge lengths for which $\pi_T$ is strict and reversible with respect to $X\setminus\{x\}$, where $x=\arg\min_{x'\in X}FP_T(x')$: deleting only the species with the lowest FP index reverses the whole strict ranking.
4. (Realizability) If $n\ge2$, then for every vector $\theta\in\mathbb R_+^n$ of strictly positive values there are strictly positive edge lengths for $T$ with $FP_T(x_i)=\theta_i$ for all $i$.

## Remarks

The source's claims beyond the statement above. Fischer, Francis and Wicke, Lemma 7 (Appendix): "Let $T$ be a rooted binary phylogenetic tree on leaf set $X = \{x_1, \dots, x_n\}$, and let $\theta = (\theta_1, \dots, \theta_n) \in \mathbb{R}_+^n$ be a vector of strictly positive values. Then, there exist strictly positive edge lengths for $T$ such that the induced FP indices equal $\theta$, i.e. $FP_T(x_i) = \theta_i$ for all $i = 1, \dots, n$." Their definition of a rooted binary phylogenetic $X$-tree adds: "For technical reasons, if $|X| = 1$, we additionally allow $T$ to consist of a single vertex, which is at the same time the root and only leaf of $T$." (Section 2). For that tree the lemma fails as printed; the Expansion gives the example.

## Expansion

If both leaves $x_i,x_j$ of a cherry survive, deletions elsewhere change their FP values by the same amount (they share every edge except their own pendant edges, which keep length and descendant count), so their relative order cannot flip, contradicting reversibility. For sufficiency, induct on $n$ with $T=(T_a,T_b)$: deleting leaves raises the FP values of survivors (shared edges are split among fewer descendants), and two rescaling moves preserve strict reversible rankings, namely multiplying all edge lengths by $k>0$ (scales every FP value by $k$) and adding $d>0$ to every pendant edge (shifts every FP value by $d$). These let one interleave the reversed rankings of $T_a$ and $T_b$ consistently and choose the two root edges. The caterpillar has a single cherry, so item 3 is item 2 there.

(Derived, not stated in the source.) Item 4 needs $n\ge2$: for $|X|=1$ the tree is a single vertex with no edges, so $FP_T(x_1)=0$, and no strictly positive $\theta_1$ is attained. For $n\ge2$ the root is not a leaf, and one can give every inner edge a length $\varepsilon\gt0$ and the pendant edge of $x_i$ the length $\theta_i-\varepsilon S_i$, where $S_i=\sum_e 1/D_e$ over the inner edges on the path from the root to $x_i$; this is strictly positive for $\varepsilon$ small enough, and then $FP_T(x_i)=\theta_i$.

## Sources

- M. Fischer, A. Francis, K. Wicke, "Phylogenetic diversity rankings in the face of extinctions: the robustness of the Fair Proportion index", arXiv:2107.00748 (2021), <https://doi.org/10.48550/arXiv.2107.00748>. Read in arXiv:2107.00748v1: Section 2 (definitions), Section 3.1 (Theorems 1 and 2, Corollary 1) and the Appendix (Lemmas 1–5 and 7, Corollary 2).
