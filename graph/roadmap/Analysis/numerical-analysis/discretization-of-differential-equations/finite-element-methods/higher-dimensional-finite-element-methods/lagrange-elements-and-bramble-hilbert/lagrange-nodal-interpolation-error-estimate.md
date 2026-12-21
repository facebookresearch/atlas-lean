# Local and global Lagrange nodal interpolation error estimates

On a shape-regular family of simplicial triangulations, the degree-$r$ Lagrange nodal interpolant achieves optimal algebraic convergence rates in every Sobolev seminorm $W^{m,p}$ whenever $W^{s,p}$ embeds continuously into continuous functions.

Let $d \ge 1$, let $r \ge 1$, let $1 \le p \le \infty$, and let $s$ be an integer satisfying $1 \le s \le r + 1$ and $s > d / p$ (or $s \ge d$ when $p = 1$), so that $W^{s,p}(\hat{T}) \hookrightarrow C^0(\hat{T})$ on the reference simplex $\hat{T}$ and nodal evaluation is continuous. Let $\mathcal{T}_h$ be a shape-regular conforming simplicial triangulation of a polyhedral domain $\Omega \subset \mathbb{R}^d$ with shape constant $\sigma = \max_{T \in \mathcal{T}_h} h_T / \rho_T$ and mesh size $h = \max_{T \in \mathcal{T}_h} h_T$. Let $I_h$ denote the global degree-$r$ Lagrange nodal interpolant and $I_T$ the local degree-$r$ Lagrange nodal interpolant on $T$, so that $(I_h u)|_T = I_T u$ for continuous $u$. Then there exists $C = C(d, r, p, \sigma) > 0$ such that for every $T \in \mathcal{T}_h$, every integer $0 \le m \le s$, and every $u \in W^{s,p}(T)$,

$$
|u - I_T u|_{W^{m,p}(T)} \le C \, h_T^{s - m} |u|_{W^{s,p}(T)}.
$$

Summing the $p$-th powers over all $T \in \mathcal{T}_h$ (with $1 \le p < \infty$, or taking the maximum for $p = \infty$) yields for every $u \in W^{s,p}(\Omega)$,

$$
\Bigl( \sum_{T \in \mathcal{T}_h} |u - I_h u|_{W^{m,p}(T)}^p \Bigr)^{1/p} \le C \, h^{s - m} |u|_{W^{s,p}(\Omega)},
$$

and in particular for $p = 2$, $s = r + 1 > d / 2$, $\|u - I_h u\|_{L^2(\Omega)} \le C h^{r+1} |u|_{H^{r+1}(\Omega)}$ and $|u - I_h u|_{H^1(\Omega)} \le C h^r |u|_{H^{r+1}(\Omega)}$.

In two dimensions the $L^2$ estimate needs no shape regularity: on a polygon $\Omega \subset \mathbb{R}^2$ with any family of triangulations and for $2 \le s \le r + 1$, $\|u - I_h u\|_{L^2(\Omega)} \le c\, h^s |u|_{H^s(\Omega)}$ with an absolute constant, while the $H^1$ estimate $|u - I_h u|_{H^1(\Omega)} \le c'\, h^{s-1} |u|_{H^s(\Omega)}$ holds on a shape-regular family, with $c'$ depending only on the bound on $h_T/\rho_T$.

## Depends on

- [Unisolvence and H¹-conformity of simplicial Lagrange finite elements](simplicial-lagrange-finite-elements.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)
- [Bramble–Hilbert lemma](bramble-hilbert-lemma.md)
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)

## Proof depends on

- [Bramble–Hilbert lemma](bramble-hilbert-lemma.md)
- [Shape-regular triangulations and affine reference-element Sobolev scaling](shape-regular-triangulation-and-affine-scaling.md)
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Theorem 4.4.4 and Corollary 4.4.20, pp. 108–110.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 3, Theorem 3.1.6, p. 124.
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 4, Section 7, Theorems 4.4–4.6 (interpolation estimates, shape constant $\sigma_T = h_T/\rho_T$). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
