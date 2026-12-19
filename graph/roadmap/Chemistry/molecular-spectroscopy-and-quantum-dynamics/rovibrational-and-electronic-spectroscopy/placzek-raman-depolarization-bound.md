# Placzek Polarizability Theory and Raman Depolarization Bound

In Placzek's polarizability approximation, orientationally averaged Raman intensities depend only on the mean and anisotropy of the derived polarizability tensor, and the depolarization ratio for linearly polarized excitation lies between 0 and 3/4, reaching 3/4 for every non-totally-symmetric mode.

Let $\alpha$ be a real symmetric $3 \times 3$ tensor, nonzero, representing a transition polarizability in the molecule-fixed frame; in Placzek's approximation (nondegenerate ground electronic state, excitation frequency far from electronic resonances, harmonic vibrations), the fundamental of normal mode $k$ has $\alpha = (\partial\alpha/\partial Q_k)_0\,\langle 1|Q_k|0\rangle$. Define the mean polarizability and the anisotropy

$$
a = \tfrac13\operatorname{tr}\alpha, \qquad \gamma^2 = \tfrac12\left[(\alpha_{xx}-\alpha_{yy})^2 + (\alpha_{yy}-\alpha_{zz})^2 + (\alpha_{zz}-\alpha_{xx})^2\right] + 3\left(\alpha_{xy}^2 + \alpha_{yz}^2 + \alpha_{zx}^2\right),
$$

both invariant under rotations. For laboratory axes $X, Y, Z$, averaging $R\alpha R^{\mathsf T}$ over $R \in SO(3)$ with Haar measure gives

$$
\langle \alpha_{ZZ}^2\rangle = \frac{45a^2 + 4\gamma^2}{45}, \qquad \langle \alpha_{XZ}^2\rangle = \frac{\gamma^2}{15} .
$$

Hence the depolarization ratio for incident light linearly polarized along $Z$ and scattered light observed perpendicular to the incident direction, $\rho = \langle\alpha_{XZ}^2\rangle/\langle\alpha_{ZZ}^2\rangle$, is

$$
\rho = \frac{3\gamma^2}{45a^2 + 4\gamma^2}, \qquad 0 \le \rho \le \tfrac34,
$$

with $\rho = \tfrac34$ if and only if $a = 0$, and $\rho = 0$ if and only if $\gamma = 0$. Since $\operatorname{tr}(\partial\alpha/\partial Q_k)_0$ vanishes unless $Q_k$ is totally symmetric, every Raman-active non-totally-symmetric mode has $\rho = \tfrac34$, and $\rho < \tfrac34$ is possible only for totally symmetric modes.

## Context

The depolarization ratio is the main experimental criterion for identifying totally symmetric vibrations in Raman spectra of gases and liquids. Placzek's theory reduces the measurement to two rotational invariants of the polarizability derivative.

## Depends on

None.

## Proof depends on

None.

## Expansion

Decompose $\alpha = aI + \beta$ with $\beta$ traceless symmetric; the isotropic and anisotropic parts transform by inequivalent irreducible representations of $SO(3)$, so cross terms average to zero. Schur orthogonality gives $\langle (R\beta R^{\mathsf T})_{ZZ}^2\rangle = \tfrac{2}{15}\operatorname{tr}\beta^2$ and $\langle (R\beta R^{\mathsf T})_{XZ}^2\rangle = \tfrac{1}{10}\operatorname{tr}\beta^2$, and $\operatorname{tr}\beta^2 = \tfrac23\gamma^2$. The bounds follow because $\rho$ increases in $\gamma^2/a^2$ toward the limit $3/4$. The symmetry statement uses that $\operatorname{tr}\alpha$ is invariant under the point group, so its derivative along a coordinate of species $\Gamma_k$ vanishes unless $\Gamma_k$ is totally symmetric. Prerequisites: Haar integrals of quadratic polynomials in rotation-matrix entries, the isotropic/traceless decomposition, and invariance arguments for derivatives of invariant functions.

## Sources

- D. A. Long, The Raman Effect: A Unified Treatment of the Theory of Raman Scattering by Molecules, Wiley (2002), Ch. 5, [doi:10.1002/0470845767](https://doi.org/10.1002/0470845767)
