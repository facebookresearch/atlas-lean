# Kuhn-Condon Rotatory-Strength Sum Rule

The rotatory strengths of all transitions out of a molecular ground state sum to zero, so the circular dichroism integrated over the whole spectrum vanishes.

Let $H$ be a molecular Hamiltonian with normalized ground state $|0\rangle$, let $\boldsymbol\mu = \sum_j q_j\mathbf r_j$ be the electric dipole operator and $\mathbf m$ the magnetic dipole operator, the sum of orbital terms $\frac{q_j}{2m_jc}\mathbf r_j\times\mathbf p_j$ and of spin terms. Let $R_{0n}$ be the rotatory strengths of [Rosenfeld Optical Rotatory Strength Theorem](rosenfeld-rotatory-strength-formula.md), extended to all spectral components of $H$: for a Borel set $S$ of energies let $R_0(S) = \operatorname{Im}\langle 0|\boldsymbol\mu\cdot P(S)\mathbf m|0\rangle$, where $P$ is the spectral measure of $H$. Assume $\mu_\alpha|0\rangle$ and $m_\alpha|0\rangle$ lie in $L^2$ for $\alpha = x, y, z$. Then

$$
\sum_{n} R_{0n} + R_0(\sigma_{\mathrm c}) = 0,
$$

where the sum runs over all eigenvalues (including the ground level, whose term vanishes when $|0\rangle$ is real) and $\sigma_{\mathrm c}$ is the continuous spectrum; in particular, for a Hamiltonian with purely discrete spectrum, $\sum_n R_{0n} = 0$. Consequently the total circular dichroism, whose band integrals $\int \Delta\varepsilon(\nu)\,\nu^{-1}d\nu$ are proportional to the rotatory strengths, vanishes when integrated over all bands, and for a model with finitely many transitions the term of order $\nu^{-2}$ in the large-$\nu$ expansion of $\beta(\nu)$ cancels, so $\beta(\nu) = O(\nu^{-4})$.

## Context

The Kuhn-Condon sum rule constrains chiroptical spectra globally: positive and negative circular dichroism bands must balance. It is a standard check on computed rotatory strengths and on the completeness of measured spectra.

## Depends on

- [Rosenfeld Optical Rotatory Strength Theorem](rosenfeld-rotatory-strength-formula.md)

## Proof depends on

- [Rosenfeld Optical Rotatory Strength Theorem](rosenfeld-rotatory-strength-formula.md)

## Expansion

Completeness $P(\mathbb R) = I$ gives $\sum_n R_{0n} + R_0(\sigma_{\mathrm c}) = \operatorname{Im}\sum_\alpha\langle\mu_\alpha 0|m_\alpha 0\rangle$. Each component $\mu_\alpha$ commutes with $m_\alpha$: positions commute with spins, different particles commute, and $[r_\alpha, (\mathbf r\times\mathbf p)_\alpha] = \sum_{\beta\gamma}\varepsilon_{\alpha\beta\gamma} r_\beta[r_\alpha, p_\gamma] = i\hbar\sum_\beta\varepsilon_{\alpha\beta\alpha}r_\beta = 0$. Hence $\langle\mu_\alpha 0|m_\alpha 0\rangle = \langle 0|\mu_\alpha m_\alpha|0\rangle$ is the expectation of a symmetric product of commuting Hermitian operators and is real, so the imaginary part vanishes. The high-frequency statement follows by expanding $(\nu_{n0}^2 - \nu^2)^{-1} = -\nu^{-2}(1 + \nu_{n0}^2\nu^{-2} + \cdots)$ for finitely many terms. Prerequisites: spectral measures and completeness, commutation relations of position, momentum and spin, domain conditions for products of unbounded operators, and the relation between band-integrated circular dichroism and rotatory strength.

## Sources

- W. Kuhn, The physical significance of optical rotatory power, Trans. Faraday Soc. 26, 293-308 (1930), [doi:10.1039/TF9302600293](https://doi.org/10.1039/TF9302600293)
- E. U. Condon, Theories of Optical Rotatory Power, Rev. Mod. Phys. 9, 432-457 (1937), [doi:10.1103/RevModPhys.9.432](https://doi.org/10.1103/RevModPhys.9.432)
