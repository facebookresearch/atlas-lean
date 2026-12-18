# Bach–Graf–Solovej Correlation Estimate

For any $N$-fermion state with one-particle reduced density matrix $\gamma$, the Coulomb repulsion energy is bounded below by the direct minus exchange energy of $\gamma$, up to an error controlled by $\mathrm{Tr}(\gamma - \gamma^2)$ and $\int \rho_\gamma^{5/3}$, so correlation is small when $\gamma$ is nearly a projection.

Let $N \ge 2$ and let $\Psi \in \bigwedge^N L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace)$ be normalized with finite kinetic energy, $\Psi \in H^1$. Let $\gamma$ be its one-particle reduced density matrix (a trace-class operator with $0 \le \gamma \le 1$ and $\mathrm{Tr}\, \gamma = N$), with kernel $\gamma(x\sigma, y\tau)$, and let $\rho_{\gamma}(x) = \sum_{\sigma} \gamma(x\sigma, x\sigma)$ be its density. Define the direct and exchange energies

$$
D(\rho_{\gamma}) = \frac{1}{2} \iint \frac{\rho_{\gamma}(x) \rho_{\gamma}(y)}{|x - y|} \, dx \, dy, \qquad X(\gamma) = \frac{1}{2} \sum_{\sigma, \tau} \iint \frac{|\gamma(x\sigma, y\tau)|^2}{|x - y|} \, dx \, dy.
$$

Then for every $\varepsilon \in (0, 1/3)$ there is a constant $C_\varepsilon < \infty$, independent of $N$ and $\Psi$, such that

$$
\Big\langle \Psi, \sum_{1 \le i < j \le N} \frac{1}{|x_i - x_j|} \Psi \Big\rangle \ge D(\rho_{\gamma}) - X(\gamma) - C_\varepsilon \, N^{1/6+\varepsilon} \Big( \int_{\mathbb{R}^3} \rho_\gamma^{5/3} \Big)^{1/2} \big( \mathrm{Tr}(\gamma - \gamma^2) \big)^{1/3-\varepsilon}.
$$

For a Slater determinant $\gamma$ is a projection, the error term vanishes, and the inequality is an equality.

## Context

Bach's correlation inequality quantifies how far the true electron repulsion can fall below its Hartree-Fock value in terms of the deviation of the one-particle matrix from a projection. It is the key estimate behind the proof that Hartree-Fock theory reproduces heavy-atom energies through order $Z^{5/3}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the Coulomb kernel as a superposition of products of ball indicators, $|x-y|^{-1} = \frac{1}{\pi} \int_0^{\infty} \int_{\mathbb{R}^3} \chi_{B(z,s)}(x) \chi_{B(z,s)}(y) \, s^{-5} \, dz \, ds$ (Fefferman-de la Llave). For each ball the two-body observable is $\mathcal{N}_B(\mathcal{N}_B - 1)$ with $\mathcal{N}_B$ the second quantization of the indicator, and its deviation from the Hartree-Fock value is bounded below using positivity of the variance of $\mathcal{N}_B$ together with the operator inequality $0 \le \gamma \le 1$, giving errors controlled by $\mathrm{Tr}(\chi_B (\gamma - \gamma^2))$. Small balls are handled separately with the kinetic energy, and optimizing the splitting radius yields the product form of the error. Prerequisites are the Fefferman-de la Llave decomposition, second quantization of one-body multiplication operators on antisymmetric spaces, trace-class estimates for $\gamma - \gamma^2$, the Lieb-Thirring inequality $\int \rho_\gamma^{5/3} \le C\,\mathrm{Tr}(-\Delta\gamma)$ to control the small-ball contributions, and the optimization over the cutoff radius.

## Sources

- [V. Bach, Error bound for the Hartree-Fock energy of atoms and molecules, Commun. Math. Phys. 147 (1992) 527-548](https://doi.org/10.1007/BF02097241)
- [G. M. Graf and J. P. Solovej, A correlation estimate with applications to quantum systems with Coulomb interactions, Rev. Math. Phys. 6 (1994) 977-997](https://doi.org/10.1142/S0129055X94000328)
