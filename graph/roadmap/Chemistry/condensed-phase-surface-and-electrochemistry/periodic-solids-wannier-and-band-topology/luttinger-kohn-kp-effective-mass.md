# Luttinger–Kohn k·p Effective-Mass Theorem

Near a non-degenerate band extremum of a periodic Schrödinger operator, the band energy is quadratic in the crystal-momentum offset, with an inverse effective-mass tensor given exactly by second-order k·p perturbation theory over momentum matrix elements.

Let $V \in L^{\infty}(\mathbb{R}^3)$ be real and periodic with respect to a lattice $\Gamma$ with unit cell $\mathcal{C}$, and let $m > 0$, $\hbar > 0$. For $\mathbf{k} \in \mathbb{R}^3$ let

$$
H(\mathbf{k}) = \frac{1}{2m}\big(-i\hbar\nabla + \hbar\mathbf{k}\big)^2 + V
$$

act on $L^2(\mathbb{R}^3/\Gamma)$ with eigenvalues $E_1(\mathbf{k}) \le E_2(\mathbf{k}) \le \cdots$. Fix $n$ and $\mathbf{k}_0$, and assume that $E_n(\mathbf{k}_0)$ is a simple eigenvalue of $H(\mathbf{k}_0)$ and that $\mathbf{k}_0$ is a critical point of $E_n$. Let $\{u_l\}_{l \ge 1}$ be an orthonormal eigenbasis of $H(\mathbf{k}_0)$ with $H(\mathbf{k}_0)u_l = E_l u_l$, $E_l = E_l(\mathbf{k}_0)$, and define the momentum matrix elements

$$
p^{i}_{nl} = \int_{\mathcal{C}} \overline{u_n}\,\big(-i\hbar\partial_i + \hbar k_{0,i}\big)u_l\, d^3r, \qquad i = 1,2,3 .
$$

Then $E_n$ is real-analytic near $\mathbf{k}_0$, the series below converges absolutely, and as $\mathbf{q} \to 0$,

$$
E_n(\mathbf{k}_0 + \mathbf{q}) = E_n(\mathbf{k}_0) + \frac{\hbar^2}{2}\sum_{i,j=1}^{3} q_i\,(M^{-1})_{ij}\,q_j + O(\lvert\mathbf{q}\rvert^3),
$$

with the inverse effective-mass tensor

$$
(M^{-1})_{ij} = \frac{\delta_{ij}}{m} + \frac{2}{m^2}\sum_{l \ne n}\frac{\operatorname{Re}\big(p^{i}_{nl}\,p^{j}_{ln}\big)}{E_n - E_l}.
$$

At a non-degenerate band minimum $M^{-1}$ is positive semidefinite, and at a non-degenerate band maximum it is negative semidefinite.

## Context

The effective-mass tensor controls carrier mobility, excitons, shallow dopant levels and quantum-confined nanostructures in semiconductors. Luttinger and Kohn also showed that a slowly varying perturbing potential reduces to an envelope-function Schrödinger equation with this tensor, and that degenerate extrema lead to matrix-valued effective Hamiltonians such as the Luttinger Hamiltonian for valence bands.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $H(\mathbf{k}_0 + \mathbf{q}) = H(\mathbf{k}_0) + \frac{\hbar}{m}\mathbf{q}\cdot\mathbf{p} + \frac{\hbar^2 q^2}{2m}$ with $\mathbf{p} = -i\hbar\nabla + \hbar\mathbf{k}_0$, an analytic family of type (A), so Kato–Rellich perturbation theory gives analyticity of the simple eigenvalue. The first-order term is $\frac{\hbar}{m}\mathbf{q}\cdot\mathbf{p}_{nn}$, which vanishes because $\mathbf{k}_0$ is critical (Hellmann–Feynman gives $\nabla E_n = \frac{\hbar}{m}\mathbf{p}_{nn}$). The second-order Rayleigh–Schrödinger coefficient is $\frac{\hbar^2q^2}{2m} + \frac{\hbar^2}{m^2}\sum_{l\ne n}\frac{\lvert \mathbf{q}\cdot\mathbf{p}_{nl}\rvert^2}{E_n - E_l}$, which symmetrizes to the stated tensor. Absolute convergence follows from $\sum_l \lvert p^i_{nl}\rvert^2 = \lVert p^i u_n\rVert^2 < \infty$ and the uniform gap $\lvert E_n - E_l\rvert \ge g > 0$ for $l \ne n$. Prerequisites include Kato–Rellich analytic perturbation theory for simple eigenvalues, the second-order perturbation formula with an infinite spectral sum, and compactness of the resolvent on the torus.

## Sources

- [J. M. Luttinger, W. Kohn, Motion of electrons and holes in perturbed periodic fields, Phys. Rev. 97 (1955) 869–883](https://doi.org/10.1103/PhysRev.97.869)
