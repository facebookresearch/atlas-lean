# Hoffmann–Ostenhof inequality for electron wavefunctions

Let $N$ be a positive integer, let $S=\{\uparrow,\downarrow\}$ be the spin set, and write a normalized $N$-electron wavefunction as spin components $\Psi_s:(\mathbb R^3)^N\to\mathbb C$ indexed by $s=(s_1,\ldots,s_N)\in S^N$. Assume that exchanging two position–spin pairs changes the sign of the wavefunction, that the real and imaginary parts of each component belong to $H^1(\mathbb R^{3N})$, and that $\sum_{s\in S^N}\int_{\mathbb R^{3N}}|\Psi_s|^2=1$. Define the one-particle density by

$$
\rho_\Psi(r)=N\sum_{s\in S^N}\int_{(\mathbb R^3)^{N-1}}|\Psi_s(r,r_2,\ldots,r_N)|^2\,dr_2\cdots dr_N.
$$

For $N=1$ the integral over the other positions is omitted. Then $\sqrt{\rho_\Psi}\in H^1(\mathbb R^3)$ and

$$
\int_{\mathbb R^3}|\nabla\sqrt{\rho_\Psi}(r)|^2\,dr\le\sum_{j=1}^N\sum_{s\in S^N}\int_{\mathbb R^{3N}}|\nabla_{r_j}\Psi_s|^2.
$$

Here $\nabla_{r_j}$ is the weak gradient in the three spatial coordinates of particle $j$; the right-hand side is twice the kinetic energy in the convention with a factor of $1/2$.

## Depends on

- [Sobolev space $H^1(U)$](../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

None.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, "Universal Functionals in Density Functional Theory", in Density Functional Theory — Modeling, Mathematical Analysis, Computational Methods, and Applications, doi:10.1007/978-3-031-22340-2_3; arXiv:1912.10424v4 (2022), one-body density notation, p. 3, and §2.1, Eq. (4), p. 4.
