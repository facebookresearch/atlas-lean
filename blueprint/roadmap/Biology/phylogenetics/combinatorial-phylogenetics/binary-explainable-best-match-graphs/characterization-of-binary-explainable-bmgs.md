# Characterization of binary-explainable BMGs

This page asks which properly colored digraphs on a gene set are best match graphs that a fully resolved (binary) gene tree can explain. It gives the answer in terms of sink-freeness and an extended set of informative triples, and says which trees then explain the graph.

Let $(\vec G,\sigma)$ be a properly vertex-colored digraph on the gene set $L$, with colors denoting species. It is a **best match graph (BMG)** if some leaf-colored tree $(T,\sigma)$ *explains* it: $(x,y)$ is an arc iff $\sigma(x)\ne\sigma(y)$ and $y$ is a closest relative of $x$ in $T$ (minimal last common ancestor) among the genes of color $\sigma(y)$. The graph is **sf-colored** (sink-free) if every vertex has an out-neighbor of every other color. A triple $ab|c$ is the rooted tree on three distinct leaves $a,b,c$ in which the last common ancestor of $a$ and $b$ lies strictly below the root. Writing $E$ for the arc set of $\vec G$, its **informative** and **forbidden** triples are

$$\mathscr{R}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ (a,b)\in E,\ (a,b')\notin E\},\qquad \mathscr{F}=\{ab|b':\sigma(a)\ne\sigma(b)=\sigma(b'),\ b\ne b',\ (a,b),(a,b')\in E\}.$$

A BMG is **binary-explainable** if a binary (fully resolved) tree explains it. Define the extended informative triple set

$$\mathscr{R}_{\mathrm{bin}}(\vec G,\sigma)=\mathscr{R}(\vec G,\sigma)\cup\{bb'|a:\ ab|b'\in\mathscr{F}(\vec G,\sigma),\ \sigma(b)=\sigma(b')\}.$$

A tree $T'$ is *displayed* by a tree $T$ if $T'$ can be obtained from a subtree of $T$ by contracting edges. $T$ is a *refinement* of $T'$ if, in addition, both have the same leaf set. A triple set is *consistent* if some tree displays all its triples. For a consistent triple set $\mathscr{R}$ on $L$, the *Aho tree* $\mathrm{Aho}(\mathscr{R},L)$ is the tree built by the algorithm BUILD. The children of its root correspond one-to-one to the connected components of the Aho graph on $L$, which has an edge $xy$ whenever $xy|z\in\mathscr{R}$ for some $z\in L$. The subtree below each child is built in the same way from the triples of $\mathscr{R}$ on that component's genes.

**Theorem.** A properly colored digraph $(\vec G,\sigma)$ is binary-explainable if and only if (i) it is sf-colored and (ii) $\mathscr{R}_{\mathrm{bin}}$ is consistent (displayed by some tree). In that case every refinement of the Aho tree $\mathrm{Aho}(\mathscr{R}_{\mathrm{bin}},L)$ explains $(\vec G,\sigma)$.

## Expansion

In a binary tree, two genes $b,b'$ of the same color that are both best matches of $a$ must lie in a common subtree not containing $a$, so the forbidden triple $ab|b'$ forces the resolved triple $bb'|a$; this is why binary explanations display $\mathscr{R}_{\mathrm{bin}}$. Conversely, a tree displaying $\mathscr{R}_{\mathrm{bin}}$ displays all informative triples and, displaying $bb'|a$, cannot display the forbidden $ab|b'$, so the pair $(\mathscr{R},\mathscr{F})$ is consistent and the general triple characterization of BMGs applies.

## Sources

- David Schaller, Manuela Geiß, Marc Hellmuth and Peter F. Stadler, "Best Match Graphs with Binary Trees", arXiv:2011.00511 (2020), Theorem 1, <https://doi.org/10.48550/arXiv.2011.00511>.
