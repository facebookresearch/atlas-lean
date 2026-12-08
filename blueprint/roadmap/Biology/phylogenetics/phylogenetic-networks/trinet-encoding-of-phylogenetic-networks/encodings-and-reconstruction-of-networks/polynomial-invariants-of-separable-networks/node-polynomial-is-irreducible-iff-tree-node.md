# Node polynomial is irreducible iff tree node

This page concerns the polynomial attached to each node of an internally multi-labelled network, which extends the Liu polynomial. It asks for which nodes this polynomial cannot be factored.

**Setting.** An *internally multi-labelled network* (IMLN) on $X = \{x_1,\dots,x_n\}$ is a rooted DAG without parallel arcs in which every leaf (node of out-degree $0$) has in-degree $1$ and carries a label $\varphi(u) \in X$, each label of $X$ being used and several leaves possibly sharing a label; the root is the only node of in-degree $0$ and has out-degree $1$ or $2$; every other node is a *tree node* (in-degree $1$, out-degree $2$), a *reticulation* (in-degree $2$, out-degree $1$) or an *elementary node* (in-degree $1$, out-degree $1$). A root of out-degree $1$ is an elementary node, a root of out-degree $2$ is a tree node, and the leaves also count as tree nodes. The reticulations and the elementary nodes carry labels from $\lambda_1,\dots,\lambda_r$, distinct reticulations carry distinct labels, and no elementary node carries the label of a reticulation.

Define $p : V(N) \to \mathbb{Z}[x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y]$, where $x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y$ are variables, recursively:

$$p(u) = \begin{cases} \varphi(u) & u \text{ a leaf with label } \varphi(u),\\ y + p(v_1)\,p(v_2) & u \text{ a tree node with children } v_1, v_2,\\ \lambda_i\,p(v) & u \text{ has a single child } v \text{ and label } \lambda_i. \end{cases}$$

On phylogenetic trees this is the Liu polynomial. A polynomial is *irreducible* when it is not a unit and is not a product of two non-units of $\mathbb{Z}[x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y]$.

**Proposition.** For any IMLN, $p(u)$ is irreducible exactly when $u$ is a tree node, $u$ being any node of the IMLN.

## Depends on

None.

## Proof depends on

None.

## Expansion

Irreducibility of $y + p(v_1)p(v_2)$ lets one read off the tree nodes and their child polynomials by factoring.

## Sources

- Joan Carles Pons, Tomás M. Coronado, Michael Hendriksen and Andrew Francis, "A polynomial invariant for a new class of phylogenetic networks", PLOS ONE 17 (2022), e0268181, <https://doi.org/10.1371/journal.pone.0268181>; numbering as in arXiv:2112.15179: Proposition 18.
