# Single leaf label suffices on separable networks

This page concerns separable phylogenetic networks whose leaves are not labelled, while their reticulations still are. It asks whether the polynomial invariant still identifies such networks when every leaf carries one and the same label.

**Setting.** A *rooted binary phylogenetic network* is a rooted DAG without parallel arcs whose root has out-degree $2$, whose leaves have in-degree $1$, and whose other inner nodes are *tree nodes* (in-degree $1$, out-degree $2$) or *reticulations* (in-degree $2$, out-degree $1$); the leaves and the root also count as tree nodes. It is *internally labelled* when its $r$ reticulations are bijectively labelled by $\lambda_1,\dots,\lambda_r$. Here all leaves carry the same label $x$ in place of distinct labels; this models networks whose leaves are unlabelled.

Define $p : V(N) \to \mathbb{Z}[x,\lambda_1,\dots,\lambda_r,y]$, a ring in the $r+2$ variables $x,\lambda_1,\dots,\lambda_r,y$, recursively:

$$p(u) = \begin{cases} x & u \text{ a leaf},\\ y + p(v_1)\,p(v_2) & u \text{ a tree node with children } v_1, v_2,\\ \lambda_i\,p(v) & u \text{ a reticulation with child } v \text{ and label } \lambda_i, \end{cases}$$

and $p(N) = p(\rho_N)$ at the root $\rho_N$. Here $N_1 \cong N_2$ means that some bijection between the nodes of $N_1$ and those of $N_2$ maps arcs onto arcs and keeps the labels of reticulations.

A node $v$ is a *strong descendant* of $u$ (and $u$ a *strong ancestor* of $v$) if some directed path from $u$ to $v$, a *strong path*, has only reticulation nodes as internal nodes.

Let $u$ be a non-leaf tree node of such a network with children $v^{(1)}, v^{(2)}$, let $w_1, w_2$ be the (possibly equal) tree nodes that strongly descend from $u$, $w_x$ being $v^{(x)}$ when $v^{(x)}$ is a tree node and otherwise the first tree node below $v^{(x)}$, and let $U(u)$ be the set of tree nodes other than $u$ that are strong ancestors of $w_1$ or $w_2$; for $w_1 \ne w_2$, let $U_3(u)$ be the set of nodes of $U(u)$ that are strong ancestors of both $w_1$ and $w_2$. The node $u$ is *not separable* if neither $v^{(1)}$ nor $v^{(2)}$ is a tree node and either (a) $w_1 \ne w_2$ and every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ or of $v^{(2)}$ lies in $U_3(u)$, or (b) $w_1 = w_2$ and, with $v$ the first reticulation that is a strong descendant of both $v^{(1)}$ and $v^{(2)}$, every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ is a strong ancestor of some reticulation other than $v$ on the strong path from $v^{(2)}$ to $v$, and every tree node $u_1 \ne u$ that is a strong ancestor of $v^{(2)}$ is a strong ancestor of some reticulation other than $v$ on the strong path from $v^{(1)}$ to $v$. Otherwise $u$ is *separable*: some child of $u$ is a tree node; or $w_1 \ne w_2$ and some tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ or of $v^{(2)}$ is not in $U_3(u)$; or $w_1 = w_2$ and some tree node $u_1 \ne u$ that is a strong ancestor of $v^{(1)}$ (resp. $v^{(2)}$) is a strong ancestor of no reticulation other than $v$ on the strong path from $v^{(2)}$ (resp. $v^{(1)}$) to $v$. The network is *separable* if all its non-leaf tree nodes are separable.

**Proposition.** Let $N_1, N_2$ be internally labelled separable phylogenetic networks with $r$ reticulations. If all leaves carry the same label $x$, then $p(N_1) = p(N_2)$ already implies $N_1 \cong N_2$, giving an invariant in $r+2$ variables for unlabelled separable networks.

## Depends on

None.

## Proof depends on

- [Liu polynomial is complete on separable networks](liu-polynomial-is-complete-on-separable-networks.md)
- [IMLN polynomial detects strong-path equivalence](imln-polynomial-detects-strong-path-equivalence.md)

## Expansion

Comparing unlabelled networks requires trying all bijective labellings of reticulations, but no permutation of leaf labels.

## Sources

- Joan Carles Pons, Tomás M. Coronado, Michael Hendriksen and Andrew Francis, "A polynomial invariant for a new class of phylogenetic networks", PLOS ONE 17 (2022), e0268181, <https://doi.org/10.1371/journal.pone.0268181>; numbering as in arXiv:2112.15179: Proposition 38 (Section 4).
