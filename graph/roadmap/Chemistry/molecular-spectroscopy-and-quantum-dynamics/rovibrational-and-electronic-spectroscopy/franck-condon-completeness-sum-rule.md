# Franck-Condon Factor Sum Rule and r-Centroid Theorem

Franck-Condon factors out of a fixed vibrational level sum to one over all upper-state levels including the continuum, their energy-weighted first moment equals the vertical energy difference averaged over the lower level, and r-centroids give exact transition moments for linear moment functions.

Let $\mu > 0$ and let $H'' = T + V''$, $H' = T + V'$, with $T = -\frac{\hbar^2}{2\mu}\frac{d^2}{dr^2}$, be self-adjoint Schrodinger operators on the same space $L^2(I)$ ($I = (0,\infty)$ with Dirichlet condition, or $I = \mathbb{R}$), with real potentials, so both states share the reduced mass. Let $\chi''$ be a real normalized eigenfunction of $H''$ with eigenvalue $E''$. Let $\{\chi'_{v'}\}$ be the real normalized eigenfunctions of the discrete spectrum of $H'$ with eigenvalues $E'_{v'}$, let $\nu$ be the spectral measure of $H'$ in the state $\chi''$, and let $\nu_c$ be its continuous part. Define Franck-Condon factors $q_{v'} = \langle \chi'_{v'}|\chi''\rangle^2$. Then

$$
\sum_{v'} q_{v'} + \nu_c(\mathbb{R}) = 1 .
$$

If moreover $\chi''$ lies in the domain of $H'$ and $H'\chi'' = H''\chi'' + (V' - V'')\chi''$, then

$$
\sum_{v'} q_{v'}\,(E'_{v'} - E'') + \int (E - E'')\,d\nu_c(E) = \langle \chi''|V' - V''|\chi''\rangle .
$$

If $r\chi'' \in L^2(I)$, define for $\langle\chi'_{v'}|\chi''\rangle \ne 0$ the r-centroid $\bar r_{v'} = \langle \chi'_{v'}|r|\chi''\rangle/\langle\chi'_{v'}|\chi''\rangle$. Then for any electronic transition moment of the form $M_e(r) = m_0 + m_1 r$ with constants $m_0, m_1$, one has exactly $\langle \chi'_{v'}|M_e|\chi''\rangle = M_e(\bar r_{v'})\,\langle \chi'_{v'}|\chi''\rangle$. In the Condon approximation ($M_e$ constant) the band intensity of $v'' \to v'$ is proportional to $|M_e|^2 q_{v'}$.

## Context

These relations make the Franck-Condon principle quantitative: they normalize vibrational band intensities, locate the band center at the vertical transition energy, and justify r-centroid analyses of coordinate-dependent transition moments.

## Depends on

None.

## Proof depends on

None.

## Expansion

The first identity is $\nu(\mathbb{R}) = \lVert\chi''\rVert^2 = 1$ split into point and continuous parts, the point masses being $\nu(\{E'_{v'}\}) = q_{v'}$ (for simple eigenvalues, as for one-dimensional Schrodinger operators). The second is $\int E\,d\nu(E) = \langle\chi''|H'\chi''\rangle = E'' + \langle\chi''|(V'-V'')\chi''\rangle$, using the domain hypothesis and the first identity to subtract $E''$. The r-centroid identity is linearity of the matrix element in $M_e$. Prerequisites: the spectral theorem and spectral measures for self-adjoint operators, simplicity of eigenvalues of one-dimensional Schrodinger operators, and the first-moment formula $\int E\,d\nu = \langle\psi|H\psi\rangle$ for $\psi$ in the domain.

## Sources

- E. U. Condon, Nuclear Motions Associated with Electron Transitions in Diatomic Molecules, Phys. Rev. 32, 858-872 (1928), [doi:10.1103/PhysRev.32.858](https://doi.org/10.1103/PhysRev.32.858)
