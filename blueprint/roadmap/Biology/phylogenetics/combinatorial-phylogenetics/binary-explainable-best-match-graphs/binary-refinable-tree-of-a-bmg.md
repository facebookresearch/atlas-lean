# Binary-refinable tree of a BMG

This page defines a tree attached to a best match graph that a binary gene tree can explain. The tree is built from the graph's extended informative triples.

Let $(\vec G,\sigma)$ be a properly vertex-colored digraph on the gene set $L$, with colors denoting species. It is a **best match graph (BMG)** if some leaf-colored tree $(T,\sigma)$ *explains* it: $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ in $T$ (minimal last common ancestor) among the genes of color $\sigma(y)$. A triple $ab|c$ is the rooted tree on three distinct leaves $a,b,c$ in which the last common ancestor of $a$ and $b$ lies strictly below the root. Writing $E$ for the arc set of $\vec G$, its **informative** and **forbidden** triples are

$$\mathscr{R}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ (a,b)\in E,\ (a,b')\notin E\},\qquad \mathscr{F}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ b\ne b',\ (a,b),(a,b')\in E\}.$$

A BMG is **binary-explainable** if a binary (fully resolved) tree explains it. Define the extended informative triple set

$$\mathscr{R}_{\mathrm{bin}}(\vec G,\sigma)=\mathscr{R}(\vec G,\sigma)\cup\{bb'|a:\ ab|b'\in\mathscr{F}(\vec G,\sigma),\ \sigma(b)=\sigma(b')\}.$$

A tree *displays* a triple if the triple can be obtained from a subtree of the tree by contracting edges. A triple set is *consistent* if some tree displays all its triples. For a consistent triple set $\mathscr{R}$ on $L$, the *Aho tree* $\mathrm{Aho}(\mathscr{R},L)$ is the tree built by the algorithm BUILD. The children of its root correspond one-to-one to the connected components of the Aho graph on $L$, which has an edge $xy$ whenever $xy|z\in\mathscr{R}$ for some $z\in L$. The subtree below each child is built in the same way from the triples of $\mathscr{R}$ on that component's genes.

**Definition.** For a binary-explainable BMG, the *binary-refinable tree* (BRT) is $(\mathrm{Aho}(\mathscr{R}_{\mathrm{bin}},L),\sigma)$.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Best Match Graphs with Binary Trees", arXiv:2011.00511 (2020), Section 4, Definition (binary-refinable tree), <https://doi.org/10.48550/arXiv.2011.00511>.
