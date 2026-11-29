# Reticulation-labelled Liu polynomial is a complete invariant of separable networks

**Setting.** A rooted binary phylogenetic network $N$ on $X = \{x_1,\dots,x_n\}$ is a rooted DAG without parallel arcs whose leaves are bijectively labelled by $X$, whose root has out-degree $2$, and whose other inner nodes are *tree nodes* (in-degree $1$, out-degree $2$) or *reticulations* (in-degree $2$, out-degree $1$). It is *internally labelled* when its $r$ reticulations are bijectively labelled by $\lambda_1,\dots,\lambda_r$. More generally, an *internally multi-labelled network* (IMLN) allows several leaves with the same label and nodes of in- and out-degree $1$ (elementary nodes) carrying reticulation labels.

Define $p : V(N) \to \mathbb{Z}[x_1,\dots,x_n,\lambda_1,\dots,\lambda_r,y]$ recursively:

$$p(u) = \begin{cases} \varphi(u) & u \text{ a leaf with label } \varphi(u),\\ y + p(v_1)\,p(v_2) & u \text{ a tree node with children } v_1, v_2,\\ \lambda_i\,p(v) & u \text{ has a single child } v \text{ and label } \lambda_i, \end{cases}$$

and $p(N) = p(\rho_N)$ at the root. On phylogenetic trees this is the Liu polynomial.

A node $v$ is a *strong descendant* of $u$ (and $u$ a *strong ancestor* of $v$) if some directed path from $u$ to $v$, a *strong path*, has only reticulation or elementary nodes as internal nodes. For IMLNs $N_1, N_2$ and a permutation $\sigma$ of their labels with $\sigma(X) = X$, $N_1$ and $N_2$ are *equivalent modulo strong paths* if (i) $p(N_1) = {}^{\sigma}p(N_2)$, (ii) some bijection $f$ between their sets of tree nodes maps every pair of tree nodes $u, v$ with $v$ a strong descendant of $u$ to a pair with $f(v)$ a strong descendant of $f(u)$, and (iii) $p(u) = {}^{\sigma}p(f(u))$ for every tree node $u$ of $N_1$.

Let $u$ be a tree node of a phylogenetic network with children $v^{(1)}, v^{(2)}$, let $w_1, w_2$ be the (possibly equal) tree nodes that strongly descend from $u$, let $P$ be the set of reticulations on the strong paths from $u$ to $w_1$ and $w_2$, and let $U(u)$ be the set of tree nodes other than $u$ that are strong ancestors of $w_1$ or $w_2$. A node $u_1 \in U(u)$ *enters at* $v \in P$ if some strong path from $u_1$ to $v$ contains no other node of $P$. Then $u$ is *separable* if both children are tree nodes, or some $u_1 \in U(u)$ enters at exactly one or exactly two nodes of $P$, all of them strong descendants of the same child $v^{(x)}$ (the source's sets $U_1^{(x)}$ and $U_2^{(x)}$). The network is *separable* if all its tree nodes are separable.

**Theorem.**

1. For IMLNs $N_1, N_2$ and a label permutation $\sigma$ fixing $X$ setwise, $p(N_1) = {}^{\sigma}p(N_2)$ if and only if $N_1$ and $N_2$ are equivalent modulo strong paths.
2. For any IMLN, $p(u)$ is irreducible exactly when $u$ is a tree node.
3. If $N_1, N_2$ are internally labelled separable phylogenetic networks and $p(N_1) = {}^{\sigma}p(N_2)$, then $N_1 \cong N_2$. Thus $p$ is a complete invariant of internally labelled separable networks up to isomorphism.
4. Every orchard network is separable, so the invariant is complete on orchard networks.
5. If all leaves carry the same label $x$, then $p(N_1) = p(N_2)$ already implies $N_1 \cong N_2$, giving an invariant in $r+2$ variables for unlabelled separable networks.

## Depends on

- [Orchard networks and cherry picking](../../../orchard-phylogenetic-networks/orchard-networks-and-cherry-picking.md)

## Expansion

Unfolding each reticulation duplicates the subnetwork below it and turns the network into a multi-labelled tree, from which the network can be recovered by folding; $p$ is unchanged under unfolding, so it only sees the network up to the information carried along strong paths. Irreducibility of $y + p(v_1)p(v_2)$ lets one read off the tree nodes and their child polynomials by factoring. Separability guarantees that no two distinct tree nodes share the same child polynomial pair, so the bijection between tree nodes that equality of polynomials provides extends to an isomorphism of networks. Comparing unlabelled networks requires trying all bijective labellings of reticulations, but no permutation of leaf labels.

The source's Definition 28 prints that $u$ is separable if both children are tree nodes or some tree node $u_1 \ne u$ "is a strong ancestor of $v^{(1)}$ (or $v^{(2)}$) but not of any other strong descendant of $u$, or is a strong ancestor of $v^{(1)}$ (or $v^{(2)}$) and of one of its strong descendants". Read literally, the second clause holds for every strong ancestor of $v^{(x)}$ and the first leaves "other" unspecified. The page states the definition through the partition $U(u) = U_1^{(1)} \cup U_1^{(2)} \cup U_2^{(1)} \cup U_2^{(2)} \cup U_3$ that the source sets up just before it and uses in its proofs and in its Remark on non-separable nodes (for $w_1 \ne w_2$, $u$ is not separable exactly when every other strong ancestor of $v^{(1)}, v^{(2)}$ lies in $U_3$).

## Sources

- Joan Carles Pons, Tomás M. Coronado, Michael Hendriksen and Andrew Francis, "A polynomial invariant for a new class of phylogenetic networks", PLOS ONE 17 (2022), e0268181, <https://doi.org/10.1371/journal.pone.0268181>; numbering as in arXiv:2112.15179: Definitions 1–4, 24, 28, Proposition 18, Theorems 26, 35–37 and Proposition 38 (Section 4).
