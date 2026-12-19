# Successive constrained minima for mixed Laplacian eigenvalues

**Theorem (Ivrii, Theorem 13.1.4(ii)–(iii)).** Let $\Omega$ be a bounded smooth domain, let $D$ be its Dirichlet boundary part, and write $R=\partial\Omega\setminus D$. For a real Robin coefficient $\alpha$, let $V_D$ be the space of $H^1(\Omega)$ functions with zero trace on $D$ and set

$$Q_{\alpha,D}(u)=\int_\Omega |\nabla u|^2\,dx+\alpha\int_R |\operatorname{Tr}u|^2\,d\sigma,$$

where $\operatorname{Tr}u$ is the boundary trace and $d\sigma$ is surface measure. Write $\lambda_1\le\lambda_2\le\cdots$ for the eigenvalues associated with this form, repeated according to multiplicity. There are corresponding $L^2(\Omega)$-orthonormal eigenfunctions $u_1,u_2,\ldots$ such that for every $k\ge 1$,

$$\lambda_k=\min\{Q_{\alpha,D}(u):u\in V_D,\ \|u\|_{L^2(\Omega)}=1,\ \langle u,u_j\rangle_{L^2(\Omega)}=0\text{ for }1\le j<k\},$$

and $u_k$ attains the minimum. For $k=1$ there are no orthogonality constraints.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), §13.1.1, p. 359, equations (13.1.1)–(13.1.5), for the energy and boundary data; §13.1.2, pp. 360–361, Theorem 13.1.4(i)–(iii) and its proof, for the ordered eigenfunctions and successive constrained minima in the finite-energy space.
