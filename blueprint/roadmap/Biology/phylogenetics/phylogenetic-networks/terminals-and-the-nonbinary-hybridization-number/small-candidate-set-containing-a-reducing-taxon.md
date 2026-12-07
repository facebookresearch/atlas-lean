# Small candidate set containing a reducing taxon

This page describes a candidate set of taxa, built from terminals or from minimal clusters, for the step of a branching algorithm that deletes one taxon to lower the reticulation number of the cluster set of two rooted trees. It asks how large the set is and what it contains.

Let $T_1, T_2$ be rooted phylogenetic trees on taxon set $\mathcal X$, not necessarily binary, with no nontrivial common pendant subtrees, and let $\mathcal C = Cl(T_1) \cup Cl(T_2)$ be their clusters. Here a cluster is a proper subset of $\mathcal X$, and $Cl(T)$ is the set of clusters represented by edges of $T$, which are the sets of taxa below the edges. A cluster is non-singleton if it has at least two taxa. A minimal cluster is a non-singleton cluster of $\mathcal C$ that contains no other non-singleton cluster of $\mathcal C$. A common pendant subtree is a set $\mathcal X^* \subseteq \mathcal X$ that is a cluster of some refinement of each tree and on which the two restricted trees have a common refinement. It is nontrivial if $|\mathcal X^*| > 1$.

A network represents a cluster if it displays some tree on $\mathcal X$ that has that cluster. The reticulation number of a network is the sum, over its nodes of positive indegree, of the indegree minus one. Let $r(\mathcal C)$ be the minimum number of reticulations of a rooted phylogenetic network representing all clusters of $\mathcal C$. For $Y \subseteq \mathcal X$, $\mathcal C \setminus Y$ is the cluster set restricted to $\mathcal X \setminus Y$, that is, the result of removing the elements of $Y$ from each cluster of $\mathcal C$.

For $x, y \in \mathcal X$ write $x \to_{\mathcal C} y$ if every non-singleton cluster of $\mathcal C$ containing $x$ also contains $y$. A taxon $x$ is a **terminal** if there is no $x' \ne x$ with $x \to_{\mathcal C} x'$.

**Theorem.** Suppose $r(\mathcal C) \ge 1$. Let $\mathcal X'$ be any $2r(\mathcal C)+1$ terminals if there are more than $2r(\mathcal C)$ of them, and otherwise two taxa from each minimal cluster, at least one a terminal. Then $|\mathcal X'| \le 6\,r(\mathcal C)$ and some $x \in \mathcal X'$ satisfies $r(\mathcal C \setminus \{x\}) = r(\mathcal C) - 1$.

## Sources

- Teresa Piovesan, Steven Kelk, "A simple fixed parameter tractable algorithm for computing the hybridization number of two (not necessarily binary) trees", arXiv (2012); IEEE/ACM Transactions on Computational Biology and Bioinformatics (2013). Section 5, Theorem 1. <https://doi.org/10.48550/arXiv.1207.6090>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(1) (2013), 18–25, <https://doi.org/10.1109/tcbb.2012.134>; the locator above refers to the arXiv version.
