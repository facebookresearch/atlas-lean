# Shape-regular triangulations and affine reference-element Sobolev scaling

Under an invertible affine map from a reference simplex $\hat{T}$ to a physical simplex $T$, Sobolev seminorms transform with explicit powers of the simplex diameter and inradius, controlled solely by the shape-regularity ratio.

Let $d \ge 1$, let $\hat{T} \subset \mathbb{R}^d$ be a fixed reference $d$-simplex with diameter $\hat{h}$ and inradius $\hat{\rho} > 0$ (radius of the largest inscribed ball), and let $F_T(\hat{x}) = B_T \hat{x} + b_T$ map $\hat{T}$ bijectively onto a nondegenerate $d$-simplex $T$ with diameter $h_T$ and inradius $\rho_T > 0$. For $v \in W^{m,p}(T)$ ($m \ge 0$, $1 \le p \le \infty$), define $\hat{v} = v \circ F_T \in W^{m,p}(\hat{T})$. The seminorm $|\cdot|_{W^{m,p}}$ is the sum of the $L^p$ norms of the weak derivatives of exact order $m$. Then

$$
|v|_{W^{m,p}(T)} \le C(m, d) \, \|B_T^{-1}\|_2^m \, |\det B_T|^{1/p} \, |\hat{v}|_{W^{m,p}(\hat{T})},
$$

and symmetrically

$$
|\hat{v}|_{W^{m,p}(\hat{T})} \le C(m, d) \, \|B_T\|_2^m \, |\det B_T|^{-1/p} \, |v|_{W^{m,p}(T)},
$$

with the geometric bounds $\|B_T\|_2 \le h_T / (2\hat{\rho})$ and $\|B_T^{-1}\|_2 \le \hat{h} / (2\rho_T)$ (note that Ciarlet writes $h_T / \hat{\rho}_C$ using the inscribed-ball diameter $\hat{\rho}_C = 2\hat{\rho}$). A family $\{\mathcal{T}_h\}$ of simplicial triangulations is shape regular (nondegenerate) if there exists a constant $\sigma > 0$ such that $h_T / \rho_T \le \sigma$ with $\rho_T > 0$ for all $T \in \mathcal{T}_h$ and all $h$; on a shape-regular family, $\|B_T\|_2 \|B_T^{-1}\|_2 \le C(\hat{T}) \sigma$.

## Expansion

Statement prerequisites:

- [Sobolev class `W^{k,p}(U)`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

Proof prerequisites:

- [Sobolev class `W^{k,p}(U)`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Sources

- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 3, Theorems 3.1.2 and 3.1.3, pp. 117–120.
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 4, Section 4.4, pp. 105–110.
