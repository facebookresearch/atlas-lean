# Edge expanders in $VNC^1$ on exactly $a$ vertices

This page concerns whether the two-sorted theory $VNC^1$ of $NC^1$ reasoning can prove that constant-degree graphs with edge expansion bounded away from zero exist with any prescribed number of vertices, not merely with at least that many, given by a function definable in the theory.

Graphs are undirected and may have parallel edges and self-loops, each self-loop at $v$ counting as one edge $v \sim v$. A graph $(V, E)$ has vertex set $V$ and edge set $E$; it is $D$-regular when every vertex lies on exactly $D$ edges. For a $D$-regular graph $(V, E)$ and a set $\emptyset \ne U \subsetneq V$ with complement $\overline{U} = V \setminus U$, let $E(U, \overline{U})$ be the set of edges between $U$ and $\overline{U}$ and

$$
\operatorname{edge-exp}_{(V,E)}(U) = \frac{|E(U, \overline{U})|}{D \cdot \min\{|U|, |\overline{U}|\}} .
$$

The theory $V^0$ is two-sorted, with numbers and binary strings $X$ (with length $|X|$ and bits $X(i)$); it has finitely many open BASIC axioms and the comprehension scheme $\exists X \le y \, \forall z < y \, (X(z) \leftrightarrow \varphi(z))$ for every $\Sigma^B_0$ formula $\varphi$ (all number quantifiers bounded, no string quantifiers) not containing $X$ free. The theory $VNC^1$ (in the form of Cook and Morioka) adds, for all $\Sigma^B_0$ formulas $\varphi[p, q]$ and $\psi$, the tree-recursion axiom $\exists Z \le 2a \, B^{\varphi, \psi}(a, \vec{x}, \vec{X}, Z)$, where $B^{\varphi, \psi}$ states that for all $i < a$, $Z(a + i) \leftrightarrow \psi(i)$ and $Z(i) \leftrightarrow \varphi(i, \vec{x}, \vec{X})[Z(2i+1), Z(2i+2)]$; that is, $Z$ evaluates a balanced binary tree of fan-in two gates. A $\Sigma^B_1$ formula has the form $\exists \vec{X} \le \vec{t} \, \varphi$ with $\varphi$ a $\Sigma^B_0$ formula. A function is $\Sigma^B_1$-definable in $VNC^1$ when its graph is given by a $\Sigma^B_1$ formula $\varphi(\vec{x}, \vec{X}, Y)$ such that $VNC^1$ proves $\forall \vec{x} \, \forall \vec{X} \, \exists! Y \, \varphi(\vec{x}, \vec{X}, Y)$. The $\Sigma^B_1$-definable functions of $VNC^1$ are exactly the uniform $NC^1$ functions, those computed by uniform families of fan-in two Boolean circuits of polynomial size and logarithmic depth. Below, $a$ ranges over numbers, $\ell$ is a natural number, and for $G(a) = (V, E)$ we write $\operatorname{edge-exp}_{G(a)}$ for $\operatorname{edge-exp}_{(V,E)}$.

**Theorem.** There are a constant $d = 2^{\ell}$ and a $\Sigma^B_1$-definable function $G$ of $VNC^1$ such that $VNC^1$ proves that for every $a$, $G(a)$ is a $4d$-regular graph on exactly $a$ vertices such that $\operatorname{edge-exp}_{G(a)}(U) \ge 1/(2 \cdot 1296)$ for every nonempty proper subset $U$ of its vertex set.

## Expansion

A variant recursion produces graphs on exactly $2^i$ vertices, and merging vertex pairs gives every size. No eigenvalues or determinants, which are not known to be $NC^1$ computable, are used.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sam Buss, Valentine Kabanets, Antonina Kolokolova, Michal Koucký, "Expander construction in $VNC^1$", *Annals of Pure and Applied Logic*, 2020, doi:10.1016/j.apal.2020.102796 (Theorem 32, in the numbering of the authors' public copy of the journal article, https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Expanders/Expanders.pdf).
