# IMLN polynomial detects strong-path equivalence

This page compares two internally multi-labelled trees, that is internally multi-labelled networks without reticulations, through the polynomial that extends the Liu polynomial to them. It asks what equality of their polynomials, up to a permutation of labels, says about how the two trees are built.

**Setting.** An *internally multi-labelled tree* (IMLT) on $X = \{x_1,\dots,x_n\}$ is an internally multi-labelled network (IMLN) without reticulation nodes. So it is a rooted directed tree without parallel arcs in which every leaf (node of out-degree $0$) has in-degree $1$ and carries a label $\varphi(u) \in X$, each label of $X$ being used and several leaves possibly sharing a label. The root is the only node of in-degree $0$ and has out-degree $1$ or $2$. Every other non-leaf node is a *tree node* (in-degree $1$, out-degree $2$) or an *elementary node* (in-degree $1$, out-degree $1$). A root of out-degree $1$ is an elementary node, a root of out-degree $2$ is a tree node, and the leaves also count as tree nodes. The elementary nodes carry labels from $\lambda_1,\dots,\lambda_r$, and several elementary nodes may carry the same label.

Define $p : V(N) \to \mathbb{Z}[x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y]$, where $x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y$ are variables, recursively:

$$p(u) = \begin{cases} \varphi(u) & u \text{ a leaf with label } \varphi(u),\\ y + p(v_1)\,p(v_2) & u \text{ a tree node with children } v_1, v_2,\\ \lambda_i\,p(v) & u \text{ has a single child } v \text{ and label } \lambda_i, \end{cases}$$

and $p(N) = p(\rho_N)$ at the root $\rho_N$. On phylogenetic trees this is the Liu polynomial.

For a permutation $\sigma$ of the labels $x_1,\dots,x_n,\lambda_1,\dots,\lambda_r$ with $\sigma(X) = X$, ${}^{\sigma}p(N)$ denotes the polynomial obtained from $p(N)$ by replacing each variable by its image under $\sigma$; it is $p({}^{\sigma}N)$, where ${}^{\sigma}N$ is $N$ with all its labels permuted by $\sigma$. Likewise ${}^{\sigma}p(u)$ for a node $u$.

A node $v$ is a *strong descendant* of $u$ (and $u$ a *strong ancestor* of $v$) if some directed path from $u$ to $v$, a *strong path*, has only reticulation or elementary nodes as internal nodes; in an IMLT these are elementary nodes. For IMLTs $N_1, N_2$ and a permutation $\sigma$ of their labels with $\sigma(X) = X$, $N_1$ and $N_2$ are *equivalent modulo strong paths* if (i) $p(N_1) = {}^{\sigma}p(N_2)$, (ii) some bijection $f$ between their sets of tree nodes maps every pair of tree nodes $u, v$ with $v$ a strong descendant of $u$ to a pair with $f(v)$ a strong descendant of $f(u)$, and (iii) $p(u) = {}^{\sigma}p(f(u))$ for every tree node $u$ of $N_1$.

**Theorem.** For IMLTs $N_1, N_2$, that is IMLNs without reticulations, and a label permutation $\sigma$ fixing $X$ setwise, $p(N_1) = {}^{\sigma}p(N_2)$ if and only if $N_1$ and $N_2$ are equivalent modulo strong paths.

## Depends on

None.

## Proof depends on

- [Node polynomial is irreducible iff tree node](node-polynomial-is-irreducible-iff-tree-node.md)

## Expansion

Unfolding each reticulation duplicates the subnetwork below it and turns the network into a multi-labelled tree, from which the network can be recovered by folding; $p$ is unchanged under unfolding, so it only sees the network up to the information carried along strong paths.

The source states Theorem 26 for all IMLNs, but its label (thm:imlt-inj) and its proof concern trees. For IMLNs with reticulations the statement fails. A network whose root has two elementary children labelled $\lambda_1$, both leading to one reticulation labelled $\lambda_2$ above a cherry, has the same polynomial as its unfolding, but the two have different numbers of tree nodes. So the page states the theorem for IMLTs.

## Sources

- Joan Carles Pons, Tomás M. Coronado, Michael Hendriksen and Andrew Francis, "A polynomial invariant for a new class of phylogenetic networks", PLOS ONE 17 (2022), e0268181, <https://doi.org/10.1371/journal.pone.0268181>; numbering as in arXiv:2112.15179: Theorem 26.
