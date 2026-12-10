# Every tree displaying R_bin refines the BRT

This page asks how the trees that display the extended informative triples of a binary-explainable best match graph relate to the graph's binary-refinable tree.

Let $(\vec G,\sigma)$ be a properly vertex-colored digraph on the gene set $L$, with colors denoting species. It is a **best match graph (BMG)** if some leaf-colored tree $(T,\sigma)$ *explains* it: $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ in $T$ (minimal last common ancestor) among the genes of color $\sigma(y)$. A triple $ab|c$ is the rooted tree on three distinct leaves $a,b,c$ in which the last common ancestor of $a$ and $b$ lies strictly below the root. Writing $E$ for the arc set of $\vec G$, its **informative** and **forbidden** triples are

$$\mathscr{R}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ (a,b)\in E,\ (a,b')\notin E\},\qquad \mathscr{F}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ b\ne b',\ (a,b),(a,b')\in E\}.$$

A BMG is **binary-explainable** if a binary (fully resolved) tree explains it. Define the extended informative triple set

$$\mathscr{R}_{\mathrm{bin}}(\vec G,\sigma)=\mathscr{R}(\vec G,\sigma)\cup\{bb'|a:\ ab|b'\in\mathscr{F}(\vec G,\sigma),\ \sigma(b)=\sigma(b')\}.$$

A tree $T'$ is *displayed* by a tree $T$ if $T'$ can be obtained from a subtree of $T$ by contracting edges. A tree *displays* a triple set if it displays each of its triples. $T$ is a *refinement* of $T'$ (it *refines* $T'$) if, in addition, both have the same leaf set. A triple set is *consistent* if some tree displays all its triples. For a consistent triple set $\mathscr{R}$ on $L$, the *Aho tree* $\mathrm{Aho}(\mathscr{R},L)$ is the tree built by the algorithm BUILD. The children of its root correspond one-to-one to the connected components of the Aho graph on $L$, which has an edge $xy$ whenever $xy|z\in\mathscr{R}$ for some $z\in L$. The subtree below each child is built in the same way from the triples of $\mathscr{R}$ on that component's genes. For a binary-explainable BMG, the *binary-refinable tree* (BRT) is $(\mathrm{Aho}(\mathscr{R}_{\mathrm{bin}},L),\sigma)$.

**Theorem.** Let $(\vec G,\sigma)$ be a binary-explainable BMG on the gene set $L$, and consider its BRT. Then, among trees on $L$, every tree displaying $\mathscr{R}_{\mathrm{bin}}$ refines it.

## Expansion

The BRT is the least resolved tree for $\mathscr{R}_{\mathrm{bin}}$, and since the closure of $\mathscr{R}_{\mathrm{bin}}$ equals the triple set of the BRT, $\mathscr{R}_{\mathrm{bin}}$ identifies it.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Best Match Graphs with Binary Trees", arXiv:2011.00511 (2020), Theorem 2, <https://doi.org/10.48550/arXiv.2011.00511>.
