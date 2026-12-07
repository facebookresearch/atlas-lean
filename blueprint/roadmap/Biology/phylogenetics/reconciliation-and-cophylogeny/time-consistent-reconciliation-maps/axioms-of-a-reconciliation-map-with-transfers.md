# Axioms of a reconciliation map with transfers

This page fixes what it means to embed an event-labeled gene tree, whose inner vertices are marked as speciations, duplications or horizontal gene transfers, into a rooted species tree. It also fixes when a species tree is called a species tree for such a gene tree.

**Setting.** Let $T=(V,E)$ be a rooted phylogenetic gene tree on a gene set $G$, $S=(W,F)$ a rooted species tree on a species set, and $\sigma:G\to$ species the assignment of genes to the species they reside in. A phylogenetic tree is a rooted tree in which no inner vertex, except possibly the root, has degree two. An event labeling $t:V\cup E\to\{\bullet,\square,\triangle,\odot\}\cup\{0,1\}$ marks each inner vertex as a speciation ($\bullet$), duplication ($\square$) or horizontal gene transfer ($\triangle$), each leaf by $\odot$, and each edge as a transfer edge ($t(e)=1$) or not ($t(e)=0$); only edges $(x,y)$ with $t(x)=\triangle$ can be transfer edges. We write $(T;t,\sigma)$ for $T$ with $t$ and $\sigma$.

In a rooted tree, $v\preceq u$ ($v$ is a descendant of $u$, $u$ an ancestor of $v$) if and only if $u$ lies on the path from the root to $v$; $v\prec u$ means $v\preceq u$ and $v\neq u$. Two vertices $u,v$ are comparable if $u\preceq v$ or $v\preceq u$, and incomparable otherwise. Edges are directed away from the root, so an edge $(u,v)$ has $u\succ v$. For a nonempty set $A$ of vertices of $S$, $\operatorname{lca}_S(A)$ is the vertex $x$ of $S$ with $a\preceq_S x$ for all $a\in A$ such that $x\preceq_S y$ for every vertex $y$ with $a\preceq_S y$ for all $a\in A$; $\operatorname{lca}_S(S)$ is $\operatorname{lca}_S$ of the set of all leaves of $S$.

The species tree $S$ is augmented by a new root $\rho_S$ and the edge $(\rho_S,\operatorname{lca}_S(S))$, so $W$ contains $\rho_S$ and $F$ contains this edge; this edge holds duplications that happen before the first speciation. The order $\preceq_S$ is extended to $W\cup F$ by $x\prec_S(u,v)$ iff $x\preceq_S v$, $(u,v)\prec_S x$ iff $u\preceq_S x$, and $(u,v)\preceq_S(a,b)$ iff $v\preceq_S b$. Write $T_{\bar E}$ for the forest obtained by deleting all transfer edges. In it, $x\preceq_{T_{\bar E}}y$ if and only if $x\preceq_T y$ and $x,y$ lie in the same connected component of $T_{\bar E}$. Let $L_{T_{\bar E}}(v)$ be the set of leaves $y$ of $T$ with $y\preceq_{T_{\bar E}}v$, and write $\sigma_{T_{\bar E}}(v)=\sigma(L_{T_{\bar E}}(v))$ for the set of species of the leaves below $v$ in $T_{\bar E}$.

**Definition.** A map $\mu:V\to W\cup F$ is a reconciliation map from $(T;t,\sigma)$ to $S$ if for all $v\in V$:

- (M1) if $t(v)=\odot$ then $\mu(v)=\sigma(v)$;
- (M2) (i) if $t(v)=\bullet$ then $\mu(v)=\operatorname{lca}_S(\sigma_{T_{\bar E}}(v))$; (ii) if $t(v)\in\{\square,\triangle\}$ then $\mu(v)\in F$ is an edge of $S$; (iii) if $t(v)=\triangle$ and $(v,w)\in E$ is a transfer edge then $\mu(v)$ and $\mu(w)$ are incomparable in $S$;
- (M3) for $v\prec_{T_{\bar E}} w$: if $t(v),t(w)\in\{\square,\triangle\}$ then $\mu(v)\preceq_S\mu(w)$, and otherwise $\mu(v)\prec_S\mu(w)$.

$S$ is called a species tree for $(T;t,\sigma)$ if such a $\mu$ exists.

## Expansion

Speciation vertices are pinned to the lca of the species they cover once transfer edges are cut, while duplications and transfers sit on edges of $S$, and the ancestor constraint keeps the vertical (non-transfer) descent of $T$ inside the ancestor order of $S$. Condition (M2.iii) is what makes a transfer move a lineage sideways into an incomparable branch. Nothing in the axioms prevents a transfer from landing in a branch that ends before the donor branch began; that is the separate question of time-consistency.

## Sources

- N. Nøjgaard, M. Geiß, D. Merkle, P. F. Stadler, N. Wieseke, M. Hellmuth, "Time-consistent reconciliation maps and forbidden time travel", *Algorithms for Molecular Biology* 13:2 (2018), Definition 2, <https://doi.org/10.1186/s13015-018-0121-8>, PMCID: PMC5800358.
