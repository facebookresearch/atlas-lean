# Friesecke Infinite Rank of Atomic and Molecular 1-RDMs

For the exact ground state of any atom or molecule with at least two electrons, the one-particle reduced density matrix has infinitely many nonzero eigenvalues, so the ground state is not a finite configuration expansion over any finite set of orbitals.

Let $N \ge 2$ and $K \ge 1$ be integers, let $Z_1, \dots, Z_K > 0$, and let $R_1, \dots, R_K \in \mathbb{R}^3$ be pairwise distinct. On the antisymmetric subspace $\bigwedge^N L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace)$ consider the self-adjoint Coulomb Hamiltonian, in atomic units,

$$
H_N = \sum_{i=1}^{N} \Big( -\frac{1}{2} \Delta_{x_i} - \sum_{\alpha=1}^{K} \frac{Z_{\alpha}}{|x_i - R_{\alpha}|} \Big) + \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|}.
$$

Assume that $E_0 = \inf \mathrm{spec}\, H_N$ is an eigenvalue, and let $\Psi$ be a normalized ground state, $H_N \Psi = E_0 \Psi$. Let $\gamma_{\Psi}$ be its one-particle reduced density matrix, the positive trace-class operator on $L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace)$ with kernel

$$
\gamma_{\Psi}(x\sigma, y\tau) = N \sum_{\sigma_2, \dots, \sigma_N} \int \Psi(x\sigma, x_2\sigma_2, \dots) \overline{\Psi(y\tau, x_2\sigma_2, \dots)} \, dx_2 \cdots dx_N.
$$

Then $\gamma_{\Psi}$ has infinitely many nonzero eigenvalues. Equivalently, there is no finite-dimensional subspace $V \subset L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace)$ with $\Psi \in \bigwedge^N V$, so $\Psi$ is not a finite linear combination of Slater determinants built from any finite orbital set.

## Context

The theorem shows that every finite configuration-interaction or multiconfiguration self-consistent field expansion of an atomic or molecular ground state with two or more electrons is strictly approximate. The obstruction is the electron-electron cusp, which no finite sum of products of orbitals can reproduce.

## Depends on

None.

## Proof depends on

None.

## Expansion

First show the equivalence: $\gamma_{\Psi}$ has finite rank if and only if $\Psi \in \bigwedge^N V$ for the finite-dimensional range $V$ of $\gamma_{\Psi}$. Assuming finite rank, the eigenvalue equation makes each orbital in $V$ lie in the domain of the one-body operator, and viewing $H_N \Psi = E_0 \Psi$ as an identity in the variable $x_1$ for fixed remaining variables shows that $\sum_{j \ge 2} |x_1 - x_j|^{-1} \Psi$ lies, as a function of $x_1$, in a fixed finite-dimensional space spanned by $V$ and its image under the one-body operator. Varying $x_2$ moves the Coulomb singularity at $x_1 = x_2$ through a continuum of positions, which a finite-dimensional function space cannot accommodate unless $\Psi$ vanishes identically near the coalescence set, contradicting unique-continuation properties of eigenfunctions. Prerequisites are the self-adjoint Coulomb Hamiltonian on Sobolev spaces with spin, one-particle reduced density matrices of antisymmetric states, the range characterization of finite-rank density matrices, and a unique-continuation or real-analyticity result for Coulomb eigenfunctions away from coalescence points.

## Sources

- [G. Friesecke, On the infinitude of non-zero eigenvalues of the single-electron density matrix for atoms and molecules, Proc. R. Soc. Lond. A 459 (2003) 47-52](https://doi.org/10.1098/rspa.2002.1027)
