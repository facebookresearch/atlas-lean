# The first two moments of a fixed-rank projection and their frontiers

Let $a_1<\cdots<a_d$ be real numbers, let $A$ be a Hermitian operator on a $d$-dimensional complex Hilbert space with an orthonormal basis $e_1,\dots,e_d$ and $Ae_j=a_je_j$, and let $1\le r<d$. For an orthogonal projection $P$ of rank $r$ put

$$
x(P)=\tfrac1r\operatorname{tr}(PA),\qquad y(P)=\tfrac1r\operatorname{tr}(PA^2),
$$

and for a set $I\subseteq\{1,\dots,d\}$ with $r$ elements put $m_I=\frac1r\sum_{j\in I}(a_j,a_j^2)$. Let

$$
B_k=\{k,\dots,k+r-1\}\quad(1\le k\le d-r+1),\qquad C_k=\{1,\dots,k\}\cup\{d-r+k+1,\dots,d\}\quad(0\le k\le r).
$$

1. The values $x(P)$ fill the interval $[x_-,x_+]$, where $x_-$ and $x_+$ are the means of the $r$ smallest and of the $r$ largest $a_j$. All pairs $(x(P),y(P))$ lie in the convex hull of the points $m_I$.
2. For $x\in[x_-,x_+]$ the smallest $y(P)$ with $x(P)=x$ is $L(x)$, where $L$ is the continuous piecewise linear function with the vertices $m_{B_1},\dots,m_{B_{d-r+1}}$ from left to right. The piece from $m_{B_k}$ to $m_{B_{k+1}}$ has the length $(a_{k+r}-a_k)/r$ in $x$ and the slope $a_k+a_{k+r}$. These slopes strictly increase with $k$, so $L$ is convex.
3. For $x\in[x_-,x_+]$ the largest $y(P)$ with $x(P)=x$ is $U(x)$, where $U$ is the continuous piecewise linear function with the vertices $m_{C_0},\dots,m_{C_r}$ from right to left. The piece from $m_{C_k}$ to $m_{C_{k-1}}$ has the length $(a_{d-r+k}-a_k)/r$ in $x$ and the slope $a_k+a_{d-r+k}$, for $1\le k\le r$. These slopes strictly increase with $k$, so $U$ is concave.

## Depends on

- [Basis trace equals trace](../../../operator-theory/spectral-theory/trace-class-and-traces/basis-trace-eq-trace.md)
- [Convex hull as the smallest convex superset](../convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [The capped simplex is the convex hull of the indicator vectors of its subsets](capped-simplex.md), for the diagonal of $P$ in the basis $e_1,\dots,e_d$
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md), for $\langle e_j,Pe_j\rangle=\|Pe_j\|^2\le1$ and for the projections onto given subspaces that attain the edges
- [The extended Hilbert-space trace of an orthogonal projection](../../../operator-algebras/traces-finiteness-and-regularity/extended-trace-of-an-orthogonal-projection.md): the trace of $P$ is $r$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157, 2014, Lemma 6.15, (6.28), pp. 167–168, for the trace convention only.

The frontiers, that is, the three items and their proofs, are derived here.
