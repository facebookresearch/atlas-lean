# Su–Schrieffer–Heeger dimerized tight-binding chain model

The Su–Schrieffer–Heeger (SSH) chain breaks single-site translational symmetry of the one-dimensional tight-binding chain into a two-site unit cell of spacing $2a$ with alternating intracell hopping $-t_1$ and intercell hopping $-t_2$.

Let $a > 0$ be the underlying interatomic spacing so that the dimerized unit cell has length $a_{\mathrm{cell}} = 2a$, let $\varepsilon_0 \in \mathbb{R}$ be a uniform on-site energy, and let $t_1, t_2 \in \mathbb{R}$ be the intracell and intercell hopping amplitudes. Each unit cell $n \in \mathbb{Z}$ contains two sublattice sites $A$ and $B$. The **Su–Schrieffer–Heeger (SSH) Hamiltonian** is the bounded self-adjoint operator $H_{\mathrm{SSH}}$ on $\ell^2(\mathbb{Z};\mathbb{C}^2)$ acting on $\psi = (\psi_{A,n}, \psi_{B,n})_{n \in \mathbb{Z}}$ by

$$
(H_{\mathrm{SSH}}\psi)_{A,n} = \varepsilon_0\psi_{A,n} - t_1\psi_{B,n} - t_2\psi_{B,n-1},
$$

$$
(H_{\mathrm{SSH}}\psi)_{B,n} = \varepsilon_0\psi_{B,n} - t_1\psi_{A,n} - t_2\psi_{A,n+1}.
$$

Its shifted operator norm obeys $\|H_{\mathrm{SSH}} - \varepsilon_0 I\| \le |t_1| + |t_2|$. Under the cell-periodic Fourier transform on $\mathbb{Z}$ with folded Brillouin zone $k \in [-\pi/(2a), \pi/(2a)]$, $H_{\mathrm{SSH}}$ is unitarily equivalent to multiplication by the $2 \times 2$ Hermitian **Bloch Hamiltonian**

$$
h(k) = \varepsilon_0 I_2 - \begin{pmatrix} 0 & t_1 + t_2 e^{-ika_{\mathrm{cell}}} \\ t_1 + t_2 e^{ika_{\mathrm{cell}}} & 0 \end{pmatrix} = \varepsilon_0 I_2 + d_x(k)\sigma_x + d_y(k)\sigma_y,
$$

where $\sigma_x, \sigma_y, \sigma_z$ are the Pauli matrices and

$$
d_x(k) = -\big(t_1 + t_2\cos(ka_{\mathrm{cell}})\big), \qquad d_y(k) = -t_2\sin(ka_{\mathrm{cell}}).
$$

Because $h_0(k) = h(k) - \varepsilon_0 I_2$ has zero diagonal, it obeys the chiral (sublattice) anticommutation symmetry $\sigma_z h_0(k) \sigma_z = -h_0(k)$.

## Context

Canonical prototype of Peierls dimerization in polyacetylene and one-dimensional symmetry-protected topological insulators. Setting $t_1 = t_2 = t$ restores single-site translational invariance by $a$.

## Depends on

- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](one-dimensional-tight-binding-band-dispersion.md)

## Proof depends on

None.

## Expansion

Boundedness and self-adjointness on $\ell^2(\mathbb{Z};\mathbb{C}^2)$ follow from Schur's test (row and column $\ell^1$ sums equal $|\varepsilon_0| + |t_1| + |t_2|$) and real symmetry of the coupling. Acting on Bloch states $(\psi_{A,n}, \psi_{B,n}) = e^{ikna_{\mathrm{cell}}}(u_A, u_B)$ produces the $2\times 2$ matrix $h(k)$ directly.

## Sources

- W. P. Su, J. R. Schrieffer and A. J. Heeger, "Solitons in Polyacetylene", *Physical Review Letters* 42, 1698–1701 (1979), [doi.org](https://doi.org/10.1103/PhysRevLett.42.1698).
- W. P. Su, J. R. Schrieffer and A. J. Heeger, "Soliton excitations in polyacetylene", *Physical Review B* 22, 2099–2111 (1980), [doi.org](https://doi.org/10.1103/PhysRevB.22.2099).
- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Chapter 1, Sections 1.1–1.2, [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
