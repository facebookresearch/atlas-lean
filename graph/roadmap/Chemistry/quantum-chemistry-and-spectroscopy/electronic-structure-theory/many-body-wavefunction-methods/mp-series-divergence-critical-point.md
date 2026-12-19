# Stillinger Critical-Point Mechanism for Moller-Plesset Divergence

The Moller-Plesset series converges at full coupling exactly when no branch point of the energy, continued in the coupling parameter, lies in the closed unit disk; in a finite basis such branch points are nonreal and come in conjugate pairs.

Let the $N$-electron space of a finite spin-orbital basis carry the Fock operator $F = \sum_p \varepsilon_p a_p^\dagger a_p$ with $\varepsilon_i < \varepsilon_a$ for all occupied $i$ and virtual $a$, so the reference determinant $\Phi_0$ is the simple lowest eigenvector of $F$, and let $H$ be the Hermitian electronic Hamiltonian. For $z \in \mathbb{C}$ put $H(z) = F + z(H - F)$. Let $E(z)$ be the eigenvalue branch of $H(z)$, holomorphic near $z = 0$, with $E(0) = \langle \Phi_0 | F | \Phi_0 \rangle$, and let $E(z) = \sum_{n \ge 0} E^{(n)} z^n$ be its Taylor series, the Moller-Plesset series, with radius of convergence $r \in (0, \infty]$.

**Theorem (singularity structure).** The branch $E$ extends real-analytically to the whole real axis. If $r < \infty$, then the circle $|z| = r$ contains a point $z_s$ beyond which $E$ cannot be continued holomorphically, every such point is nonreal, $\bar{z}_s$ is also such a point, and at $z_s$ the continued branch meets another eigenvalue branch of $H(z_s)$ at a branch point of the characteristic equation. The partial sums $\sum_{n \le K} E^{(n)}$ converge as $K \to \infty$ if $r > 1$ and diverge if $r < 1$.

**Theorem (two-state model).** For real $\alpha$, $\delta > 0$, $\gamma$ and $\beta \neq 0$, let

$$
H(z) = \begin{pmatrix} \alpha & z\beta \\ z\beta & \alpha + \delta + z\gamma \end{pmatrix}, \qquad E(z) = \alpha + \frac{\delta + z\gamma}{2} - \frac{1}{2}\sqrt{(\delta + z\gamma)^2 + 4\beta^2 z^2},
$$

with the square-root branch equal to $\delta$ at $z = 0$. The singularities of $E$ are the two branch points $z_\pm = -\delta(\gamma \pm 2i\beta)/(\gamma^2 + 4\beta^2)$, so $r = \delta / \sqrt{\gamma^2 + 4\beta^2}$, and the series diverges at $z = 1$ exactly when $\delta < \sqrt{\gamma^2 + 4\beta^2}$. When $\gamma > 0$ the branch points lie in the left half-plane, and their angle to the negative real axis tends to zero as $|\beta| / \gamma \to 0$.

## Context

Moller-Plesset perturbation theory is the most widely used correlation hierarchy, yet its series can diverge for systems such as Ne or F- in diffuse basis sets. Stillinger explained this physically: for negative coupling the electron repulsion becomes attractive while the mean-field repulsion grows, so at a critical negative coupling a cluster of electrons dissociates into the continuum; in a finite basis this critical point appears as the nonreal branch-point pair near the negative real axis described above, modeled by Olsen and coworkers with two states.

## Depends on

None.

## Proof depends on

None.

## Expansion

The characteristic polynomial $\det(\lambda - H(z))$ is monic in $\lambda$ with coefficients polynomial in $z$, so after passing to its squarefree part, any eigenvalue branch continues holomorphically along every path avoiding the finitely many zeros of the discriminant, where two roots coincide. Rellich's theorem gives real-analyticity of eigenvalue branches of the Hermitian family on the real axis, which rules out real singularities, and Schwarz reflection gives the conjugate symmetry. The existence of a singular point on the circle of convergence is the Cauchy-Hadamard principle for power series, and convergence or divergence at $z = 1$ follows from comparison with the radius. The two-state formulas are direct algebra, solving $(\delta + z\gamma)^2 + 4\beta^2 z^2 = 0$. The complete-basis critical-point argument of Stillinger is a physical mechanism and would require spectral theory of atomic Hamiltonians at negative coupling, which is beyond this statement.

## Sources

- [F. H. Stillinger, Moller-Plesset convergence issues in computational quantum chemistry, J. Chem. Phys. 112 (2000) 9711-9715](https://doi.org/10.1063/1.481608)
- [J. Olsen, P. Jorgensen, T. Helgaker and O. Christiansen, Divergence in Moller-Plesset theory: A simple explanation based on a two-state model, J. Chem. Phys. 112 (2000) 9736-9748](https://doi.org/10.1063/1.481611)
