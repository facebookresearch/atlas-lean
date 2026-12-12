# Shapley transformation of an unrooted phylogenetic tree and its failure to determine topology

Let $\mathcal{T}$ be an unrooted binary phylogenetic tree on leaf set $X = \{1, \dots, n\}$ with $n \ge 3$ (so that the leaf edges are distinct and there are $n-3$ internal edges) and positive edge lengths, leaf edges $e_1, \dots, e_n$ and internal edges $I_1, \dots, I_{n-3}$. For $S \subseteq X$ let $PD(S)$ be the total length of the smallest subtree spanning $S$. The **phylogenetic tree game** is the cooperative game $(X, PD)$, and its Shapley value is

$$ SV_i = \frac{1}{n!} \sum_{S \subseteq X,\ i \in S} (|S|-1)!\,(n-|S|)!\,\bigl( PD(S) - PD(S \setminus \{i\}) \bigr). $$

Removing an edge $k$ splits the leaves into the part $\mathcal{C}(i,k)$ containing $i$ and the far part $\mathcal{F}(i,k)$; the **split counts** are $c(i,k) = |\mathcal{C}(i,k)|$ and $f(i,k) = |\mathcal{F}(i,k)| = n - c(i,k)$.

**Shapley transformation** (Haake, Kashiwada and Su). $SV = \mathbf{M} \vec E$, where $\vec E = (\alpha_{e_1}, \dots, \alpha_{e_n}, \alpha_{I_1}, \dots, \alpha_{I_{n-3}})^\top$ is the vector of edge lengths and $\mathbf{M}$ is the $n \times (2n-3)$ matrix

$$ \mathbf{M}[i,k] = \frac{f(i,k)}{n\, c(i,k)}. $$

Its null space has dimension $n-3$, with basis $\{w_{I_k}\}_{k=1}^{n-3}$, where $(w_{I_k})_i = -\frac{f(i,I_k) - 1}{(n-2)\, c(i,I_k)}$ for $1 \le i \le n$, $(w_{I_k})_{n+k} = 1$, and all other entries are $0$. Isomorphic trees give permutation-equivalent matrices and null spaces.

**Non-identifiability.** The converse fails: there are non-isomorphic trees whose Shapley transformation matrices, and whose null spaces, are permutation-equivalent. Consequently, neither the split counts nor the Shapley values of all leaves suffice to reconstruct the tree topology.

## Expansion

Haake, Kashiwada and Su's proof of their Theorem 4 (arXiv:q-bio/0506034v2, Section 4) gives this, stated there for coalitions: because $PD$ is a sum of edge lengths, the Shapley value is additive over edges: edge $k$ contributes $\alpha_k$ to the marginal value of leaf $i$ exactly when, in a uniformly random order of the players, $i$ precedes every other leaf of $\mathcal{C}(i,k)$ but follows at least one leaf of $\mathcal{F}(i,k)$. Wicke and Fischer's proof of Theorem 5 (arXiv:1707.09908, Section 3) gives this: the non-identifiability proof checks case by case (leaf and edge in the same subtree, in different subtrees, or edge on the central part) that the two arrangements have identical split counts, so $\mathbf{M}$ coincides up to permuting leaves and edges.

## Remarks

The source's claims beyond the statement above.

- Wicke and Fischer, arXiv:1707.09908v2, Theorem 5 (p. 6): "Trees of type $T_1^*$ and $T_2^*$ as in Figure 4 induce permutation-equivalent Shapley transformation matrices and permutation-equivalent null spaces, but are not isomorphic."
- Wicke and Fischer, arXiv:1707.09908v2, proof of Theorem 5 (p. 6), the conditions on the four rooted subtrees $T_A, T_B, T_C, T_D$ of $T_1^*$ and $T_2^*$: "$|A| = |B|$, but $T_A$ and $T_B$ are of different shape" and "$|C| = |D|$, but $T_C$ and $T_D$ are of different shape."

The locators refer to the arXiv version; the published version was not read.

## Sources

- Claus-Jochen Haake, Akemi Kashiwada, Francis Edward Su, "The Shapley value of phylogenetic trees", Journal of Mathematical Biology 56 (2008), 479–497, <https://doi.org/10.1007/s00285-007-0126-2>. The Shapley transformation matrix, its null-space basis and the permutation equivalence for isomorphic trees. Published version of arXiv:q-bio/0506034v2, cited next; locators there refer to the arXiv version.
- Claus-Jochen Haake, Akemi Kashiwada, Francis Edward Su, "The Shapley value of phylogenetic trees", arXiv:q-bio/0506034v2 (2007). Section 4 (Theorem 4 and its proof). <https://doi.org/10.48550/arXiv.q-bio/0506034>
- Kristina Wicke, Mareike Fischer, "On the Shapley Value of Unrooted Phylogenetic Trees", Bulletin of Mathematical Biology 81 (2019), 618–638, <https://doi.org/10.1007/s11538-018-0392-8>. Published version of arXiv:1707.09908, cited next; locators there refer to the arXiv version.
- Kristina Wicke, Mareike Fischer, "On the Shapley value of unrooted phylogenetic trees", arXiv (2017). Section 2 (phylogenetic tree game), Section 3 (Shapley transformation matrix, null-space basis, and the non-isomorphic pairs with permutation-equivalent matrices). <https://doi.org/10.48550/arXiv.1707.09908>
