# Shape polynomial of genus-g topological RNA structures

**Setting.** An RNA diagram is a set of arcs (base pairs, possibly crossing) on backbone vertices $1,\dots,n$, each vertex in at most one arc. Thickening the backbone and arcs into ribbons gives a fatgraph; collapsing the backbone to one vertex, a diagram with $e$ arcs and $b$ boundary components has genus $g$ with $2-2g=1-e+b$. Arc $(i,i+1)$ is a *1-arc*; arcs $(i,j)$ and $(i+1,j-1)$ are *parallel*. A *shape* is a diagram with no 1-arcs and no parallel arcs, with a rainbow arc enclosing everything; the shape of a structure is obtained by collapsing every stack to a single arc, deleting 1-arcs and repeating, so shapes are the homotopy classes of arc configurations. Let $\eta_g(n,0)$ be the number of shapes of genus $g$ with $n$ arcs besides the rainbow and $S_g(z)=\sum_n\eta_g(n,0)z^n$; all arc counts of shapes on this page exclude the rainbow (the four genus-one shapes have $3$, $4$, $4$ and $5$ arcs in total).

**Theorem.** For $g\ge1$, with the unicellular-map coefficients $\kappa^{(g)}_t=a^{(g)}_t\,\mathrm{Cat}(2g+t)$,

$$S_g(z)=\sum_{t=0}^{g-1}\kappa^{(g)}_t\,z^{2g+t}(1+z)^{2g+t}.$$

In particular $S_g$ is a polynomial: for fixed genus there are finitely many shapes, every shape of genus $g$ has between $2g$ and $6g-2$ arcs, and $\eta_g(n,0)=\sum_{t=0}^{g-1}a^{(g)}_t\binom{2g+t}{n-2g-t}\mathrm{Cat}(2g+t)$. For $g=1$, $S_1(z)=z^2(1+z)^2=z^2+2z^3+z^4$: four genus-one shapes, with two, three, three and four arcs. Here $\eta_0(n,k)=|S^{(k)}_{0,n}|$, where $S^{(k)}_{0,n}$ is the set of planted plane trees with $n$ edges and $k$ labelled vertices in which every unlabelled vertex has degree at least $3$, the degree of every vertex, the root included, being its number of children plus one (the root carries an extra half-edge), so that every unlabelled vertex has at least two children (the genus-$0$ case of the source's $S^{(k)}_{g,n}$, unicellular maps with $k$ labelled vertices whose unlabelled vertices have degree at least $3$); $\eta_0(n,k)=\binom{k-1}{n+1-k}\mathrm{Cat}(k-1)$. The planted convention is the one the proof of the source's Lemma 3 counts (a vertex with $m$ children has $m+1$ sectors, so a tree with $n$ edges has $2n+1$); the source's definition speaks only of vertex degree, and with the ordinary degree of a rooted plane tree the formula fails: at $n=k=3$ there are $2$ such trees, while $\binom21\mathrm{Cat}(2)=4$.

**Uniform generation.** Fix $g\ge1$ and $n$ with $\eta_g(n,0)>0$. The following procedure outputs every shape of genus $g$ with $n$ arcs with probability $1/\eta_g(n,0)$:

1. choose $t\in\{0,\dots,g-1\}$ with probability proportional to $a^{(g)}_t\,\eta_0(n,2g+t+1)$ and set $k=2g+t+1$;
2. draw a uniform element of $S^{(k)}_{0,n}$: a uniform planted plane tree with $k-1$ edges, all $k$ vertices labelled, into which $n+1-k$ unlabelled vertices are inserted by Rémy's procedure at uniformly chosen shape-sectors (sectors where a non-leaf unlabelled vertex can be inserted keeping every unlabelled degree at least $3$);
3. choose a glue path $\big((g_i,t_i)\big)_{i\le r}$ with probability equal to its summand in the formula for $a^{(g)}_t$ divided by $a^{(g)}_t$;
4. for $i=1,\dots,r$, choose $2(g_i-g_{i-1})+1$ of the current labelled vertices uniformly and glue them into one vertex by Chapuy's gluing, which raises the genus from $g_{i-1}$ to $g_i$; the new vertex is labelled exactly when $i<r$ and $t_{i+1}-t_i=1$.

In steps 1 and 3 the page uses $t=k-2g-1$, as in the source's probability $P_g(n,k)\propto a^{(g)}_{k-2g-1}\eta_0(n,k)$, and the glue-path convention $t_1=1$ of the unicellular-map page; the source's Algorithm 1 prints $t\leftarrow k-2g$ and the initial status $t_0=t_1=0$, which do not match its own $P_g(n,k)$ or Table 2.

## Expansion

Every vertex of the unicellular map dual to a shape has degree at least $3$, since a degree-one vertex would be a 1-arc and a degree-two vertex a pair of parallel arcs (the rainbow rules out the remaining case). Shapes therefore correspond to unicellular maps without low-degree vertices, and the trisection recursion reduces genus-$g$ shapes to planar (genus-$0$) shapes with $k=2g+t+1$ labelled vertices, counted by $\eta_0(n,k)$. For these, Rémy's bijection gives $(2k-n-2)\eta_0(n,k)=(n+2-k)\eta_0(n+1,k)$ (each tree in $S^{(k)}_{0,n+1}$ has $n+2-k$ unlabelled vertices to remove; the source's Corollary 3 prints the factor $n+1-k$, which contradicts its own closed form: at $n=2$, $k=3$ the left side is $2\cdot2=4$ and $\eta_0(3,3)=4$, so the factor is $1=n+2-k$, not $0$) and hence $\eta_0(n,k)=\binom{k-1}{n+1-k}\mathrm{Cat}(k-1)$; summing with the weights $a^{(g)}_t$ yields the polynomial. Finiteness of shapes per genus is what makes topological folding algorithms that enumerate structures of bounded genus run in polynomial time, and uniform shape generation supports sampling-based studies of pseudoknot topology.

## Depends on

- [Generating function of unicellular maps of genus g](unicellular-map-generating-function-of-genus-g.md)

## Sources

- F. W. D. Huang, C. M. Reidys, "Shapes of topological RNA structures", arXiv:1403.2908 (2014), Section "Some basic facts" (Proposition 1), Section "Shapes of fixed genus": Proposition 3, Theorem 3 (after Rémy), Corollary 3, Theorem 4; Section "Uniform generation" (the probabilities $P_g(n,k)$, Algorithm 1 and Proposition 4), and Lemma 3 and Corollary 3 (shape-sectors, $\eta_0(n,k)$), <https://doi.org/10.48550/arXiv.1403.2908>.
