# Truncated modified equation of a one-step method

Let $m$ be a positive integer, $V\subseteq\mathbb R^m$ a nonempty open set, and $F:V\to\mathbb R^m$ a smooth vector field. Let $\Phi_h(y)$ be a one-step map for $\dot y=F(y)$, jointly smooth in $(h,y)$ on a neighborhood of $\{0\}\times V$, with $\Phi_0(y)=y$ and $\left.\partial_h\Phi_h(y)\right|_{h=0}=F(y)$. There is a unique sequence of smooth vector fields $F_j:V\to\mathbb R^m$, indexed by $j\ge2$, with the following property. For each integer $N\ge1$, let $\psi_{N,h}(t,y)$ be the value at time $t$ of the solution starting at $y$ of

$$\dot y=F(y)+\sum_{j=2}^N h^{j-1}F_j(y),$$

where the sum is empty for $N=1$. For every nonempty compact $K\subset V$ there are constants $A>0$ and $\delta>0$ such that, for every $y\in K$ and $0<h\le\delta$, the solution is defined through time $h$ and

$$\|\Phi_h(y)-\psi_{N,h}(h,y)\|\le A h^{N+1},$$

where $\|\cdot\|$ is the Euclidean norm. The constants may depend on $N$ and $K$ but not on $h$ or $y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, Acta Numerica 12 (2003), 399–450, doi:10.1017/S0962492902000144, hal-04957214v1, Section 4.1, Theorem 4.1 and equations (4.3)–(4.6).
