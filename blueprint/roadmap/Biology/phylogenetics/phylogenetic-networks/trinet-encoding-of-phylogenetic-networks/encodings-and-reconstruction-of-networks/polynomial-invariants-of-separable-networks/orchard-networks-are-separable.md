# Orchard networks are separable

This page relates two classes of rooted binary phylogenetic networks, orchard networks and separable networks. It asks how they relate, and what this means for the polynomial invariant of internally labelled separable networks.

**Setting.** A *rooted binary phylogenetic network* $N$ on $X = \{x_1,\dots,x_n\}$ is a rooted DAG without parallel arcs whose leaves are bijectively labelled by $X$, the label of a leaf $u$ being $\varphi(u)$, whose root has out-degree $2$, and whose other inner nodes are *tree nodes* (in-degree $1$, out-degree $2$) or *reticulations* (in-degree $2$, out-degree $1$); the leaves and the root also count as tree nodes. It is *internally labelled* when its $r$ reticulations are bijectively labelled by $\lambda_1,\dots,\lambda_r$. A phylogenetic network is *orchard* when some sequence of cherry reductions, each reducing a leaf of a cherry or cutting a reticulated cherry, reduces it to a single node.

Define $p : V(N) \to \mathbb{Z}[x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y]$, where $x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y$ are variables, recursively:

$$p(u) = \begin{cases} \varphi(u) & u \text{ a leaf with label } \varphi(u),\\ y + p(v_1)\,p(v_2) & u \text{ a tree node with children } v_1, v_2,\\ \lambda_i\,p(v) & u \text{ has a single child } v \text{ and label } \lambda_i, \end{cases}$$

and $p(N) = p(\rho_N)$ at the root $\rho_N$; here the nodes with a single child are the reticulations. For a permutation $\sigma$ of the labels $x_1,\dots,x_n,\lambda_1,\dots,\lambda_r$ with $\sigma(X) = X$, ${}^{\sigma}p(N)$ is the polynomial obtained from $p(N)$ by replacing each variable by its image under $\sigma$, and ${}^{\sigma}N$ is $N$ with all its labels permuted by $\sigma$. *The invariant* $p$ is *complete* on a class of networks when, for any internally labelled networks $N_1, N_2$ of that class and any such $\sigma$, $p(N_1) = {}^{\sigma}p(N_2)$ implies $N_1 \cong N_2$, that is, some bijection between the nodes of $N_1$ and those of ${}^{\sigma}N_2$ maps arcs onto arcs and keeps the labels of leaves and reticulations.

A node $v$ is a *strong descendant* of $u$ (and $u$ a *strong ancestor* of $v$) if some directed path from $u$ to $v$, a *strong path*, has only reticulation nodes as internal nodes.

Let $u$ be a non-leaf tree node of a phylogenetic network with children $v^{(1)}, v^{(2)}$, let $w_1, w_2$ be the (possibly equal) tree nodes that strongly descend from $u$, $w_x$ being $v^{(x)}$ when $v^{(x)}$ is a tree node and otherwise the first tree node below $v^{(x)}$, and let $U(u)$ be the set of tree nodes other than $u$ that are strong ancestors of $w_1$ or $w_2$; for $w_1 \ne w_2$, let $U_3(u)$ be the set of nodes of $U(u)$ that are strong ancestors of both $w_1$ and $w_2$. The node $u$ is *not separable* if neither $v^{(1)}$ nor $v^{(2)}$ is a tree node and either (a) $w_1 \ne w_2$ and every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ or of $v^{(2)}$ lies in $U_3(u)$, or (b) $w_1 = w_2$ and, with $v$ the first reticulation that is a strong descendant of both $v^{(1)}$ and $v^{(2)}$, every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ is a strong ancestor of some reticulation other than $v$ on the strong path from $v^{(2)}$ to $v$, and every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(2)}$ is a strong ancestor of some reticulation other than $v$ on the strong path from $v^{(1)}$ to $v$. Otherwise $u$ is *separable*: some child of $u$ is a tree node; or $w_1 \ne w_2$ and some tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ or of $v^{(2)}$ is not in $U_3(u)$; or $w_1 = w_2$ and some tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ (resp. $v^{(2)}$) is a strong ancestor of no reticulation other than $v$ on the strong path from $v^{(2)}$ (resp. $v^{(1)}$) to $v$. The network is *separable* if all its non-leaf tree nodes are separable.

**Theorem.** Every orchard network is separable, so the invariant is complete on orchard networks.

## Depends on

- [Orchard networks and cherry picking](../../../orchard-phylogenetic-networks/orchard-networks-and-cherry-picking.md)
- [Liu polynomial is complete on separable networks](liu-polynomial-is-complete-on-separable-networks.md)

## Proof depends on

- [Orchard networks and cherry picking](../../../orchard-phylogenetic-networks/orchard-networks-and-cherry-picking.md)
- [Liu polynomial is complete on separable networks](liu-polynomial-is-complete-on-separable-networks.md)

## Sources

- Joan Carles Pons, Tomás M. Coronado, Michael Hendriksen and Andrew Francis, "A polynomial invariant for a new class of phylogenetic networks", PLOS ONE 17 (2022), e0268181, <https://doi.org/10.1371/journal.pone.0268181>; numbering as in arXiv:2112.15179: Theorem 37 (Section 4).
