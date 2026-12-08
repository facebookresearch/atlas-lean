# Limit of SD dynamics from left and right kernels

This page concerns synthesis–degradation (SD) dynamics on a labeled digraph whose complementary digraph is not strongly connected. When the dynamics have a steady state, the page asks how the limit of a trajectory is obtained from the initial condition, the synthesis vector and the graph.

**Setting.** Let $G$ be a digraph on vertices $1,\dots,n$ (species or states) with non-negative edge labels: $e_{ij}>0$ labels an edge from $j$ to $i$, and $e_{ij}=0$ when there is no such edge. Its column-convention Laplacian $\mathcal L(G)$ has entries $(\mathcal L(G))_{ij}=e_{ij}$ for $i\ne j$ and $(\mathcal L(G))_{jj}=-\sum_{m\ne j}e_{mj}$, so $\mathbb 1^T\mathcal L(G)=0$ for the all-ones vector $\mathbb 1$. Add zeroth-order synthesis $\xrightarrow{s_i}i$ and first-order degradation $i\xrightarrow{d_i}$ at some vertices, with labels $s_i,d_i\ge0$ that are zero where the edge is absent. This gives the *synthesis–degradation (SD) dynamics*

$$\frac{d\mathbf x}{dt}=\mathcal L(G)\,\mathbf x-D\,\mathbf x+\mathbf s,\qquad D=\operatorname{diag}(d_i)\ne0,\ \ \mathbf s=(s_i)\ge0 ,$$

where $\mathbf x=(x_1,\dots,x_n)^T$ is the vector of concentrations at the vertices and $t$ is time. A *solution* is a trajectory $\mathbf x(t)$ of the SD dynamics; write $\mathbf x_0=\mathbf x(0)$ for its initial condition. A *steady state* is a vector $\mathbf x$ at which the right-hand side vanishes. A solution *converges to a steady state as $t\to\infty$* when $\mathbf x(t)$ has a limit as $t\to\infty$ and that limit is a steady state. Write $F=\mathcal L(G)-D$.

The *complementary digraph* $G^\star$ adds one vertex $\star$ with edges $\star\xrightarrow{s_i}i$ and $i\xrightarrow{d_i}\star$ for the non-zero labels. A digraph is *strongly connected* when a directed path leads from every vertex to every other vertex. Its *strongly connected components* are its largest strongly connected subgraphs, and a *terminal component* is one from which no other component can be reached. Assume $G^\star$ is not strongly connected, and let $C_{r+1},\dots,C_{r+k}$ be the terminal components of $G^\star$ that carry no degradation; they lie among the vertices $1,\dots,n$. Let $u$ be their total number of vertices. Order the vertices so that these $u$ vertices come last, giving
$$F=\begin{pmatrix}N&0\\B&T\end{pmatrix},\qquad \mathbf s=\begin{pmatrix}\mathbf s'\\ \mathbf s''\end{pmatrix},$$
where $N$ is the $(n-u)\times(n-u)$ block of $F$ on the first $n-u$ vertices, which is non-singular, $T$ is the $u\times u$ block of the Laplacian blocks of $C_{r+1},\dots,C_{r+k}$, and $B$ is the $u\times(n-u)$ block whose rows are the last $u$ vertices and whose columns are the first $n-u$ vertices. $N^{-1}$ is the inverse of $N$, and $\mathbf s'$ and $\mathbf s''$ are the entries of $\mathbf s$ at the first $n-u$ and at the last $u$ vertices.

A *spanning tree* of a digraph $C$ *rooted at* a vertex $j$ is a spanning subgraph that is a tree in which $j$ is the only vertex without outgoing edges. Its *weight* is the product of its edge labels. For a terminal component $C$, let $\hat{\boldsymbol\rho}^{C}\in\mathbb R^n$ have entry $j$ equal to the total weight of spanning trees of $C$ rooted at $j$ for each vertex $j$ of $C$, and $0$ for every other vertex, scaled so that $\mathbb 1^T\hat{\boldsymbol\rho}^{C}=1$. Let $R$ be the $n\times k$ matrix whose $i$-th column is $\hat{\boldsymbol\rho}^{C_{r+i}}$, and let $V$ be the $u\times k$ matrix of its last $u$ rows. Let $U$ be the $k\times u$ matrix obtained by transposing $V$ and replacing each non-zero entry by $1$. Let $X=-U\,B\,N^{-1}$ and let $L=\begin{pmatrix}X&U\end{pmatrix}$, a $k\times n$ matrix. Let $\mathbb I_n$ be the $n\times n$ identity matrix, and let
$$Q=\begin{pmatrix}N^{-1}&0\\0&0\end{pmatrix}\in\mathbb R^{n\times n}.$$

**Lemma.** Whenever a steady state exists, every solution converges to a steady state as $t\to\infty$, and the limit is computable from the graph through spanning-tree weights. Here the convergence is the theorem of [Convergence of SD dynamics to a steady state](convergence-of-sd-dynamics-to-a-steady-state.md), and the result of this page is the limit: the solution from $\mathbf x_0$ converges to
$$\mathbf x_{ES}=R\,L\,\mathbf x_0+(R\,L-\mathbb I_n)\,Q\,\mathbf s .$$

## Expansion

The limit is represented through left and right null vectors of $F$: the columns of $R$ span the right kernel of $F$ and the rows of $L$ span its left kernel, with $FR=0$, $LF=0$ and $LR=\mathbb I_k$. A steady state exists, so $\mathbf s''=0$ and $B\,N^{-1}\mathbf s'=0$, and the shifted variable $\mathbf y=\mathbf x+Q\mathbf s$ obeys $d\mathbf y/dt=F\mathbf y$. By the convergence theorem $\mathbf y(t)$ has a limit $\mathbf y_{ES}$. Since $L\,e^{Ft}=L$, the limit satisfies $L\mathbf y_{ES}=L\mathbf y_0$, and since $\mathbf y_{ES}$ lies in the right kernel, $\mathbf y_{ES}=R\,L\,\mathbf y_0$. Undoing the shift gives the formula.

This is the lemma after Theorem 3.4 of the source, with the construction of $R$ and $L$ that follows it.

## Depends on

- [Convergence of SD dynamics to a steady state](convergence-of-sd-dynamics-to-a-steady-state.md)

## Proof depends on

- [Existence of SD steady states, general case](existence-of-sd-steady-states-general-case.md)
- [Convergence of SD dynamics to a steady state](convergence-of-sd-dynamics-to-a-steady-state.md)

## Sources

- I. Mirzaev, D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014). <https://doi.org/10.48550/arXiv.1404.6477> — the lemma after Theorem 3.4 and the construction of $R$ and $L$ that follows it.
