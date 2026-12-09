# Symplectic rigidity versus volume-preserving flexibility in $\mathbb{R}^4$

On $(\mathbb R^4, \omega_0)$, removing the symplectic-preservation hypothesis in favor of volume preservation completely destroys non-squeezing: $B^4(r)$ embeds volume-preservingly into $Z^4(R)$ for all $r, R > 0$, but symplectically only for $r \le R$.

Let $(\mathbb R^4, \omega_0 = dx_1 \wedge dy_1 + dx_2 \wedge dy_2)$ carry its standard symplectic form and Liouville volume form $\frac{1}{2}\omega_0^2 = dx_1 \wedge dy_1 \wedge dx_2 \wedge dy_2$. For any $r > 0$ and $R > 0$:

1. **Symplectic rigidity:** There exists a symplectic embedding $(B^4(r), \omega_0) \hookrightarrow (Z^4(R), \omega_0)$ if and only if $r \le R$. Whenever $r > R$, the Gromov width strictly separates the domains:

    $$
    c_G(B^4(r), \omega_0) = \pi r^2 > \pi R^2 = c_G(Z^4(R), \omega_0).
    $$

    In the benchmark instance $r = 2 > R = 1$, $c_G(B^4(2)) = 4\pi > \pi = c_G(Z^4(1))$, so no symplectic embedding $B^4(2) \hookrightarrow Z^4(1)$ exists.

2. **Volume-preserving flexibility (hypothesis-removal check):** If the symplectic condition $\varphi^*\omega_0 = \omega_0$ is weakened to volume preservation $\varphi^*(\omega_0^2/2) = \omega_0^2/2$, the obstruction disappears completely: for every pair $r > 0$, $R > 0$ (in particular $r = 2 > R = 1$), the determinant-$1$ diagonal linear map $L_{r,R} = \operatorname{diag}(R/r, R/r, r/R, r/R)$ embeds $B^4(r)$ into $Z^4(R)$.

Thus in dimension $2n \ge 4$, symplectomorphisms form a strictly more rigid geometric category than volume-preserving diffeomorphisms, even on contractible open subsets of Euclidean space where volume poses no obstruction.

## Depends on

- [Gromov width of a symplectic manifold](gromov-width.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)
- [Explicit volume-preserving embedding of $B^4(2)$ into $Z^4(1)$](four-ball-volume-and-volume-preserving-cylinder-embedding.md)

## Proof depends on

- [Gromov width of a symplectic manifold](gromov-width.md)
- [Gromov's non-squeezing theorem](gromov-non-squeezing-theorem.md)
- [Explicit volume-preserving embedding of $B^4(2)$ into $Z^4(1)$](four-ball-volume-and-volume-preserving-cylinder-embedding.md)

## Sources

- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §0.3.A (Non-squeezing theorem and contrast with volume preservation).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §1.1 and §12.1 (Symplectic versus volume-preserving geometry in dimension $4$).
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 2, §2.1 (Symplectic rigidity versus volume-preserving flexibility).
