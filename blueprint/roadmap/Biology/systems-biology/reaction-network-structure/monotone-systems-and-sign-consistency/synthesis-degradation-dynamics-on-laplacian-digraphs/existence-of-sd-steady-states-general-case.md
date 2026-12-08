# Existence of SD steady states, general case

This page concerns synthesis–degradation (SD) dynamics on a labeled digraph whose complementary digraph is not strongly connected. In this case a steady state need not exist. The page asks for conditions on the synthesis vector and the graph that decide whether one does.

**Setting.** Let $G$ be a digraph on vertices $1,\dots,n$ (species or states) with non-negative edge labels: $e_{ij}>0$ labels an edge from $j$ to $i$, and $e_{ij}=0$ when there is no such edge. Its column-convention Laplacian $\mathcal L(G)$ has entries $(\mathcal L(G))_{ij}=e_{ij}$ for $i\ne j$ and $(\mathcal L(G))_{jj}=-\sum_{m\ne j}e_{mj}$, so $\mathbb 1^T\mathcal L(G)=0$ for the all-ones vector $\mathbb 1$. Add zeroth-order synthesis $\xrightarrow{s_i}i$ and first-order degradation $i\xrightarrow{d_i}$ at some vertices, with labels $s_i,d_i\ge0$ that are zero where the edge is absent. This gives the *synthesis–degradation (SD) dynamics*

$$\frac{d\mathbf x}{dt}=\mathcal L(G)\,\mathbf x-D\,\mathbf x+\mathbf s,\qquad D=\operatorname{diag}(d_i)\ne0,\ \ \mathbf s=(s_i)\ge0 ,$$

where $\mathbf x=(x_1,\dots,x_n)^T$ is the vector of concentrations at the vertices and $t$ is time. A *steady state* is a vector $\mathbf x$ at which the right-hand side vanishes. Write $F=\mathcal L(G)-D$. The *complementary digraph* $G^\star$ adds one vertex $\star$ with edges $\star\xrightarrow{s_i}i$ and $i\xrightarrow{d_i}\star$ for the non-zero labels. A digraph is *strongly connected* when a directed path leads from every vertex to every other vertex. The *strongly connected components* of a digraph are its largest strongly connected subgraphs. A *terminal component* is one from which no other component can be reached. A component *leaks* to $\star$ when it carries a degradation edge, and it leaks to another component when it has an edge into that component. A *perturbed Laplacian* of a strongly connected digraph $C$ is $\mathcal L(C)-\Delta$ for a non-zero diagonal matrix $\Delta$ with non-negative entries. In the block form below, $B$ is the block of $F$ whose rows are the vertices of the components collected in $T$ and whose columns are the vertices collected in $N$. $N^{-1}$ is the inverse of $N$. $\mathbf s'$ and $\mathbf s''$ are the entries of $\mathbf s$ at the vertices of $N$ and of $T$.

**Theorem.** If $G^\star$ is not strongly connected, order the vertices so that
$$F=\begin{pmatrix}N&0\\B&T\end{pmatrix},\qquad \mathbf s=\begin{pmatrix}\mathbf s'\\ \mathbf s''\end{pmatrix},$$
where $N$ collects the (non-singular, perturbed-Laplacian) blocks of strongly connected components that leak to $\star$ or to other components, and $T$ collects the Laplacian blocks of the terminal components of $G^\star$ that carry no degradation. A steady state exists if and only if
$$\mathbf s''=0\qquad\text{and}\qquad B\,N^{-1}\mathbf s'=0 .$$

## Expansion

In the general case, Gaussian elimination reduces existence to solvability of $\mathcal L_{r+i}\mathbf z^{(i)}=-\mathbf s^{(i)}+B_iN^{-1}\mathbf s'$ on each terminal block; summing with $\mathbb 1^T$ gives $\mathbb 1^T\mathbf s^{(i)}=\mathbb 1^TB_iN^{-1}\mathbf s'$, and since $\mathbf s^{(i)},B_i\ge0$ while $N^{-1}\le0$ entrywise, both sides vanish, forcing the two conditions.

This is Theorem 3.3 of the source. The sign fact $N^{-1}\le0$ is proved in its section on the inverse of non-singular perturbed matrices.

## Depends on

None.

## Proof depends on

- [Non-positive inverse of a non-singular perturbed Laplacian](non-positive-inverse-of-a-perturbed-laplacian.md)

## Sources

- I. Mirzaev, D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014). <https://doi.org/10.48550/arXiv.1404.6477> — Theorem 3.3.
