# Statistical consistency of generalized STAR

This page concerns generalized STAR methods, which infer a rooted species tree topology from a sample of rooted gene-tree topologies by averaging node-numbering distance matrices and applying a distance-based tree-selection method. It asks whether such a method recovers the species tree topology as the number of sampled gene trees grows.

Let $\sigma = (\psi,\lambda)$ be a rooted metric species tree on an $n$-taxon set $\mathcal{X}$, with topology $\psi$ and internal branch lengths $\lambda_i$ in coalescent units, and let rooted gene-tree topologies $T$ (one gene lineage per taxon) arise under the multispecies coalescent with probabilities $\mathbb{P}_\sigma(T)$. A **node numbering sequence** is $a_0 \ge a_1 \ge \cdots \ge a_{n-2} \ge a_{n-1} = 0$ with $a_\ell > a_{\ell+1}$ for some $\ell \le n-3$; it assigns $a_i$ to every internal node of a gene tree at depth $i$ (number of edges from the root), and the gene tree is metrized ultrametrically with each node at height equal to its number, so that $D_T(x,y)$ is twice the number of the most recent common ancestor of $x$ and $y$. Standard STAR uses $a_i = n - i$. A matrix **strongly fits** a topology $\psi$ if it is the leaf-distance matrix of $\psi$ with some positive edge lengths. A tree-selection method is continuous at a table strongly fitting a binary tree if it returns that tree's topology for every distance table in some neighborhood of that table. A generalized STAR method computes $D_T$ for each sampled gene tree, averages these matrices, applies the tree-selection method to the average and keeps only the topology of its output. It is **statistically consistent** for $\psi$ if, for $N$ independently sampled gene trees, the probability that the inferred topology is $\psi$ tends to $1$ as $N \to \infty$.

**Theorem.** A generalized STAR method (any such numbering, followed by any tree-selection method that returns a binary tree from a distance table strongly fitting it and is continuous at such tables, such as UPGMA or neighbor joining) is statistically consistent for the species tree topology $\psi$ when $\psi$ is binary and all $\lambda_i > 0$ (Corollary 3.3).

## Depends on

- [The multispecies coalescent](../../../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)
- [Expected STAR distances fit the species tree](expected-star-distances-fit-the-species-tree.md)

## Proof depends on

- [Expected STAR distances fit the species tree](expected-star-distances-fit-the-species-tree.md)

## Sources

- Elizabeth S. Allman, James H. Degnan, John A. Rhodes, Species tree inference by the STAR method, and generalizations, arXiv:1204.4413 (2012). <https://doi.org/10.48550/arXiv.1204.4413>. Published version: Journal of Computational Biology 20(1) (2013), 50–61, <https://doi.org/10.1089/cmb.2012.0101>; Corollary 3.3 of the arXiv version.
