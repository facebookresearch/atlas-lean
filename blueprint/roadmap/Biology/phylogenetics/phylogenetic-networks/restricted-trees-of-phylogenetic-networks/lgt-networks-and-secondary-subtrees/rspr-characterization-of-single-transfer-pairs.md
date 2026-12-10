# rSPR characterization of single-transfer pairs

This page asks which pairs of phylogenetic trees on the same labels arise as the reduced principal subtree and one reduced secondary subtree of a restricted LGT network. In other words, it asks when a second tree can be explained by a single lateral transfer added to the first.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Trees and rSPR.** A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. An *rSPR operation* on a tree removes an arc $(u,h)$, pruning the subtree rooted at $h$, and regrafts that subtree at a node $w$ that is not a descendant of $h$. The regraft either adds the arc $(w,h)$, which is allowed when $w$ is an internal node other than $u$, or inserts a new node $\hat w$ on the arc into $w$ (making $\hat w$ the root if $w$ was the root) and adds the arc $(\hat w,h)$. Finally, $u$ is suppressed if it has become elementary. The *rooted subtree-prune-and-regraft distance* $d_{rSPR}(T,T')$ is the least number of rSPR operations that transform $T$ into $T'$.

**Theorem.** For phylogenetic trees $T, T'$ on the same labels, there is a restricted LGT network $N$ with a secondary arc $e$ such that $T = \tilde T_0(N)$ and $T' = \tilde T_e(N)$ if and only if (1) the rooted subtree-prune-and-regraft distance $d_{rSPR}(T,T') = 1$, and (2) for an rSPR operation that prunes the subtree rooted at $h$ and regrafts it at $w$ to produce $T'$, the node $w$ is neither an ancestor of $h$ nor a descendant of the parent of $h$ in $T$.

## Depends on

- [Rooted SPR distance](../../../inference-and-comparison/kernelization-of-maximum-agreement-forests/rooted-spragreement-forest/rspr-dist.md)

## Proof depends on

- [Reduced principal and secondary subtrees differ](reduced-principal-and-secondary-subtrees-differ.md)

## Expansion

Replacing the principal arc into $h$ by $e$ is exactly one prune-and-regraft of the subtree at $h$, giving $d_{rSPR} = 1$; conversely, from such an rSPR one adds the arc $(w,h)$ (splitting an arc above $w$ when the regraft is onto an arc) and conditions (1)–(2) translate back into (c)–(d).

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 4, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
