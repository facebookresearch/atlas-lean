# Local Fourier energy bound for a single restriction cap

**Lemma (Bennett–Carbery–Tao, proof of Proposition 2.1).** Fix the transversal multilinear restriction setup in $\mathbb R^d$, with $d\geq 2$, and fix a thickness constant $c>0$ and a cap-radius constant $c_0>0$. Write $B(a,r)$ for the Euclidean ball of radius $r$ centered at $a$, and use the Fourier transform $\widehat g(\xi)=\int_{\mathbb R^d}e^{i\xi\cdot y}g(y)\,dy$.

There exist positive constants $m,M,C_1,C_2,C$, depending only on the fixed setup, $c$, and $c_0$, with the following property. For every $R\geq 1$, every $1\leq j\leq d$, and every $u_0\in U_j$, set $A_j^R=\Sigma_j(U_j)+B(0,cR^{-1})$ and let $n$ be a unit normal to $\Sigma_j(U_j)$ at $\Sigma_j(u_0)$. For every measurable cap $\rho\subset A_j^R\cap B(\Sigma_j(u_0),c_0R^{-1/2})$, there exist a Schwartz cutoff $\psi_\rho$ satisfying $m\leq |\psi_\rho|\leq M$ on $\rho$ and a tube $T_\rho$ centered at the origin, of length $C_1R$ along $n$ and width $C_2R^{1/2}$ in each of $d-1$ orthogonal transverse directions.

For every $f\in L^2(\mathbb R^d)$ supported in $\rho$, put $\widetilde f=f/\psi_\rho$ on $\rho$ and extend it by zero off $\rho$. Then for every $x\in\mathbb R^d$,

$$
\|\widehat f\|_{L^2(B(x,R^{1/2}))}^2
\leq C R^{-1/2}\bigl(|\widehat{\widetilde f}|^2*\mathbf 1_{T_\rho}\bigr)(x),
$$

where $\mathbf 1_{T_\rho}$ is the indicator of $T_\rho$ and $*$ denotes convolution on $\mathbb R^d$. The proof applies Jensen’s inequality to the Fourier convolution with $\widehat{\psi_\rho}$ and integrates over shifts of size at most $R^{1/2}$.

## Depends on

- [Transversal hypersurfaces and the multilinear extension operator](transversal-multilinear-restriction-setup.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 2, proof of Proposition 2.1, cap decomposition at equation (16) and the cutoff and Jensen estimates immediately following it, p. 271. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
