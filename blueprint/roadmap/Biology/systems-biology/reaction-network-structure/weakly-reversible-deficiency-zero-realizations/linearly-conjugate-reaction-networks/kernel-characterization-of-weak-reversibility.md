# Kernel characterization of weak reversibility

This page asks when the reaction graph of a mass-action network is weakly reversible. It answers the question in terms of the kernel of the network's kinetics (weighted Laplacian) matrix and the supports of the network's linkage classes.

**Setting.** A reaction network has complexes $C_1, \dots, C_m$ and reactions $C_i \to C_j$. Each reaction has a rate constant $k(i,j) > 0$, and $k(i,j) = 0$ when $C_i \to C_j$ is not a reaction. The reaction graph has the complexes as vertices and the reactions as directed edges with weights $k(i,j)$. The kinetics (weighted Laplacian) matrix $A_k \in \mathbb R^{m \times m}$ of the reaction graph has entries $[A_k]_{ii} = -\sum_{l \neq i} k(i,l)$ and $[A_k]_{ij} = k(j,i)$ for $i \neq j$. Its kernel is $\ker A_k = \{ b \in \mathbb R^m : A_k b = 0 \}$.

A **linkage class** is a maximal set of complexes that are connected by a sequence of reactions of either direction. The number of linkage classes is $\ell$. The **linkage-class supports** $\Lambda_1, \dots, \Lambda_\ell$ are the index sets of the linkage classes: $\Lambda_i \subseteq \{1, \dots, m\}$ is the set of indices $j$ such that the complex $C_j$ belongs to the $i$th linkage class. The reaction graph is **weakly reversible** if, whenever $C_i \to C_j$ is a reaction, there is a sequence of reactions $C_j = C_{\mu(1)} \to C_{\mu(2)} \to \cdots \to C_{\mu(p)} = C_i$ that leads back from $C_j$ to $C_i$. For a vector $b^{(i)} \in \mathbb R^m$, $b^{(i)}_j$ is its $j$th entry.

**Theorem (kernel characterization of weak reversibility).** Let $A_k$ be the kinetics (weighted Laplacian) matrix of a reaction graph with linkage-class supports $\Lambda_1, \dots, \Lambda_\ell$. The graph is weakly reversible if and only if $\ker A_k$ has a basis $b^{(1)}, \dots, b^{(\ell)}$ with $b^{(i)}_j > 0$ for $j \in \Lambda_i$ and $b^{(i)}_j = 0$ otherwise.

## Depends on

- [Weak reversibility is equivalent to strongly connected linkage classes](../../complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)

## Proof depends on

- [Weak reversibility is equivalent to strongly connected linkage classes](../../complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)

## Sources

- Matthew D. Johnston, David Siegel and Gábor Szederkényi, "Computing weakly reversible linearly conjugate chemical reaction networks with minimal deficiency", *Mathematical Biosciences* 241 (2013), 88–98, <https://doi.org/10.1016/j.mbs.2012.09.008>. Preprint version: arXiv:1203.5140 (2012), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.1203.5140>.
