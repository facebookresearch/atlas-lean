# Strictly decreasing numberings give strong fits

This page concerns generalized STAR node numbering sequences when species-tree branch lengths may be infinite. It asks for which numberings the expected gene-tree distance matrix under the multispecies coalescent still strongly fits the species tree topology, rather than only weakly fitting it.

Let $\sigma = (\psi,\lambda)$ be a rooted metric species tree on an $n$-taxon set $\mathcal{X}$, with topology $\psi$ and internal branch lengths $\lambda_i$ in coalescent units, and let rooted gene-tree topologies $T$ (one gene lineage per taxon) arise under the multispecies coalescent with probabilities $\mathbb{P}_\sigma(T)$. A **node numbering sequence** is $a_0 \ge a_1 \ge \cdots \ge a_{n-2} \ge a_{n-1} = 0$ with $a_\ell > a_{\ell+1}$ for some $\ell \le n-3$; it assigns $a_i$ to every internal node of a gene tree at depth $i$ (number of edges from the root), and the gene tree is metrized ultrametrically with each node at height equal to its number, so that $D_T(x,y)$ is twice the number of the most recent common ancestor of $x$ and $y$. The sequence is strictly decreasing if $a_0 > a_1 > \cdots > a_{n-1} = 0$. The expected matrix is $\mathbb{E}_\sigma(D_T) = \sum_T \mathbb{P}_\sigma(T)\, D_T$. Its entries are polynomials in $\exp(-\lambda_i)$, so a branch length $\lambda_i = \infty$ is given meaning by setting $\exp(-\lambda_i) = 0$, which is the limit as $\lambda_i \to \infty$. A matrix **strongly fits** a topology $\psi$ ultrametrically if it is the leaf-distance matrix of $\psi$ with some positive edge lengths forming an ultrametric tree (a tree whose leaves are all at the same distance from the root), and **weakly fits** $\psi$ if this holds with nonnegative edge lengths; it only weakly fits $\psi$ if it weakly fits but does not strongly fit $\psi$.

**Theorem.** If the node numbering sequence is strictly decreasing, then $\mathbb{E}_\sigma(D_T)$ strongly fits $\psi$ ultrametrically for every $\psi$ and all $\lambda_i \in (0,\infty]$; if it is not strictly decreasing, there are a binary $\psi$ and $\lambda_i \in (0,\infty]$ for which $\mathbb{E}_\sigma(D_T)$ only weakly fits $\psi$ (Theorem 3.5).

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Expected STAR distances fit the species tree](expected-star-distances-fit-the-species-tree.md)

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, Species tree inference by the STAR method, and generalizations, arXiv:1204.4413 (2012). <https://doi.org/10.48550/arXiv.1204.4413>. Published version: Journal of Computational Biology 20(1) (2013), 50–61, <https://doi.org/10.1089/cmb.2012.0101>; Theorem 3.5 of the arXiv version.
