# Bipartite vertex expanders in $VNC^1$ of any size

This page concerns whether the two-sorted theory $VNC^1$ of $NC^1$ reasoning can prove that bounded-degree bipartite graphs in which sets of vertices have many neighbours exist with every number of vertices on each side, given by the rotation map computed by a function definable in the theory.

Graphs are undirected and may have parallel edges and self-loops, each self-loop at $v$ counting as one edge $v \sim v$. A graph is given by its rotation map $\mathrm{Rot}_G(v, i) = (w, j)$, meaning that $w$ is the $i$-th neighbour of $v$ and $v$ is the $j$-th neighbour of $w$. The neighbours of a set $S$ of vertices are the vertices adjacent to some vertex of $S$. For a rational $0 < \alpha < 1$ and a number $A > 0$, an $(\alpha, A)$ bipartite vertex expander on $m + m$ vertices is a bipartite graph with sides of size $m$ and degree at most $A$ in which, for every $\ell \le m$, every set $S$ of vertices in either side with $|S| \ge \alpha \ell$ has at least $(1 - \alpha)\ell$ neighbours.

The theory $V^0$ is two-sorted, with numbers and binary strings $X$ (with length $|X|$ and bits $X(i)$); it has finitely many open BASIC axioms and the comprehension scheme $\exists X \le y \, \forall z < y \, (X(z) \leftrightarrow \varphi(z))$ for every $\Sigma^B_0$ formula $\varphi$ (all number quantifiers bounded, no string quantifiers) not containing $X$ free. The theory $VNC^1$ (in the form of Cook and Morioka) adds, for all $\Sigma^B_0$ formulas $\varphi[p, q]$ and $\psi$, the tree-recursion axiom $\exists Z \le 2a \, B^{\varphi, \psi}(a, \vec{x}, \vec{X}, Z)$, where $B^{\varphi, \psi}$ states that for all $i < a$, $Z(a + i) \leftrightarrow \psi(i)$ and $Z(i) \leftrightarrow \varphi(i, \vec{x}, \vec{X})[Z(2i+1), Z(2i+2)]$; that is, $Z$ evaluates a balanced binary tree of fan-in two gates. A $\Sigma^B_1$ formula has the form $\exists \vec{X} \le \vec{t} \, \varphi$ with $\varphi$ a $\Sigma^B_0$ formula. A function is $\Sigma^B_1$-defined in $VNC^1$ when its graph is given by a $\Sigma^B_1$ formula $\varphi(\vec{x}, \vec{X}, Y)$ such that $VNC^1$ proves $\forall \vec{x} \, \forall \vec{X} \, \exists! Y \, \varphi(\vec{x}, \vec{X}, Y)$. The $\Sigma^B_1$-definable functions of $VNC^1$ are exactly the uniform $NC^1$ functions, those computed by uniform families of fan-in two Boolean circuits of polynomial size and logarithmic depth. Below, $m$ ranges over numbers.

**Theorem.** For every fixed rational $0 < \alpha < 1$ there are $A > 0$ and a $\Sigma^B_1$-defined function $F(m)$ of $VNC^1$ such that $VNC^1$ proves that for every $m$, $F(m)$ is the rotation map of an $(\alpha, A)$ bipartite vertex expander on $m + m$ vertices.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sam Buss, Valentine Kabanets, Antonina Kolokolova, Michal Koucký, "Expander construction in $VNC^1$", *Annals of Pure and Applied Logic*, 2020, doi:10.1016/j.apal.2020.102796 (Theorem 33, in the numbering of the authors' public copy of the journal article, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Expanders/Expanders.pdf).
