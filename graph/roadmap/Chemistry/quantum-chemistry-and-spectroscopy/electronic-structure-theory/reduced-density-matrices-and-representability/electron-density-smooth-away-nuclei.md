# Smoothness of the Electron Density away from the Nuclei

For every eigenfunction of a molecular Coulomb Hamiltonian with fixed nuclei, the one-electron density is infinitely differentiable away from the nuclear positions, although the wavefunction itself is only Lipschitz at electron-electron coalescences.

Let $N \ge 1$ and $K \ge 1$ be integers, let $Z_1, \dots, Z_K > 0$, and let $R_1, \dots, R_K \in \mathbb{R}^3$ be pairwise distinct. On $L^2((\mathbb{R}^3)^N)$ consider the self-adjoint Hamiltonian

$$
H = \sum_{j=1}^{N} \Big( -\Delta_{x_j} - \sum_{\alpha=1}^{K} \frac{Z_{\alpha}}{|x_j - R_{\alpha}|} \Big) + \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|}.
$$

Let $\Psi \in L^2((\mathbb{R}^3)^N)$ satisfy $H \Psi = E \Psi$ for some $E \in \mathbb{R}$, with no symmetry or decay assumption, and define the one-electron density

$$
\rho(x) = \sum_{j=1}^{N} \int_{\mathbb{R}^{3N-3}} |\Psi(x_1, \dots, x_{j-1}, x, x_{j+1}, \dots, x_N)|^2 \prod_{i \ne j} dx_i.
$$

Then $\rho$ agrees almost everywhere with a function in $C^{\infty}(\mathbb{R}^3 \setminus \lbrace R_1, \dots, R_K \rbrace)$. The same conclusion holds for eigenfunctions with spin, by summing $\rho$ over spin configurations, and in particular for the densities of fermionic atomic and molecular eigenstates.

## Context

The result of Fournais, Hoffmann-Ostenhof, Hoffmann-Ostenhof and Sorensen shows that integrating out all but one electron removes the electron-electron cusps, so the only singularities of the density are the nuclear cusps. It justifies treating the density as a smooth variable away from nuclei in density functional theory and in the analysis of density asymptotics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof factorizes $\Psi = e^{F} \Phi$ with an explicit Jastrow-type factor $F$ built from the pair distances $|x_j - R_{\alpha}|$ and $|x_i - x_j|$, chosen to absorb the first-order Coulomb singularities, so that $\Phi$ has better regularity; this is the step that uses the Kato cusp structure. One then shows that, for $x$ away from the nuclei, derivatives in the center-of-mass-like direction of the electron at $x$ can be distributed over the other electrons, so that the only singularities met when differentiating under the integral are integrable after the regularization by $F$. Interior elliptic regularity on cones and local bounds for $\Phi$ and its derivatives then give smoothness of each term of $\rho$. Prerequisites are self-adjointness of Coulomb Hamiltonians, the local Lipschitz regularity of eigenfunctions, the Jastrow factorization with its regularity estimates, interior elliptic estimates, and differentiation under the integral sign with dominated convergence.

## Sources

- [S. Fournais, M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof and T. O. Sorensen, The electron density is smooth away from the nuclei, Commun. Math. Phys. 228 (2002) 401-415](https://doi.org/10.1007/s002200200668)
