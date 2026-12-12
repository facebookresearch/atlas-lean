# Waisman-Lebowitz Analytic Solution of the Mean Spherical Approximation

For the restricted primitive model of equal-size charged hard spheres, the mean spherical approximation is solved in closed form, giving the excess energy $\beta U/N=-(x^2+x-x\sqrt{1+2x})/(4\pi\rho\sigma^3)$ with $x=\kappa\sigma$, which reduces to Debye-Huckel as $\sigma\to0$.

Let $\sigma>0$, $\beta>0$, $\varepsilon>0$, $q>0$, and total ion density $\rho>0$ with $\eta=\pi\rho\sigma^3/6\in(0,1)$. The restricted primitive model has two species with charges $q_\pm=\pm q$ and densities $\rho/2$ each, and Gaussian-unit pair potentials $\phi_{ij}(r)=+\infty$ for $r<\sigma$ and $\phi_{ij}(r)=q_iq_j/(\varepsilon r)$ for $r\ge\sigma$. The mean spherical approximation (MSA) is the multicomponent Ornstein-Zernike equation together with

$$
h_{ij}(r)=-1\quad(r<\sigma),\qquad c_{ij}(r)=-\beta\phi_{ij}(r)\quad(r>\sigma).
$$

Let $\kappa>0$ be the Debye parameter, $\kappa^2=4\pi\beta\rho q^2/\varepsilon$, and $x=\kappa\sigma$.

**Theorem.** The MSA has a solution in which the charge-symmetric combination $\tfrac12(h_{++}+h_{+-})$ is the Percus-Yevick hard-sphere solution at packing fraction $\eta$ and the charge-antisymmetric combination is given in closed form. The excess internal energy per ion, $U/N=\tfrac{\rho}{2}\cdot\tfrac14\sum_{i,j\in\{\pm\}}\int_{r>\sigma}\phi_{ij}(r)\,g_{ij}(r)\,d\mathbf r$, equals

$$
\frac{\beta U}{N}=-\frac{x^2+x-x\sqrt{1+2x}}{4\pi\rho\sigma^3}.
$$

Equivalently $\beta U/N=-\beta q^2\Gamma/(\varepsilon(1+\Gamma\sigma))$ with $2\Gamma\sigma=\sqrt{1+2x}-1$. As $x\to0$, $\beta U/N=-\kappa^3/(8\pi\rho)+O(x^4/(\rho\sigma^3))$, the Debye-Huckel limit.

## Context

The MSA solution is the most widely used analytic theory of electrolytes beyond Debye-Huckel, and its screening parameter $\Gamma$ appears throughout the thermodynamics of ionic solutions, molten salts and ion-specific effects. It shows how finite ion size modifies Debye screening.

## Depends on

- [Wertheim-Thiele Exact Solution of the Percus-Yevick Equation for Hard Spheres](percus-yevick-hard-sphere-solution.md)

## Proof depends on

- [Wertheim-Thiele Exact Solution of the Percus-Yevick Equation for Hard Spheres](percus-yevick-hard-sphere-solution.md)
- [Baxter Wiener-Hopf Factorization of the Ornstein-Zernike Equation](baxter-ornstein-zernike-factorization.md)

## Expansion

By the charge symmetry of the model, the Ornstein-Zernike system decouples into a sum channel, which is exactly the Percus-Yevick hard-sphere problem, and a difference channel with Coulomb tail $c_D(r)=-\beta q^2/(\varepsilon r)$ outside the core. The difference channel is solved by a Baxter-type factorization adapted to a long-range tail (or by Laplace transforms), leading to a single algebraic equation for the screening parameter, $4\Gamma^2(1+\Gamma\sigma)^2=\kappa^2$. The energy is the core-surface integral of $r\,h_D(r)$, which evaluates to the stated expression, and expanding $\sqrt{1+2x}$ to third order gives the Debye-Huckel limit. Prerequisites include the decoupling of the two-component Ornstein-Zernike system, a factorization theorem for direct correlation functions with Coulomb tails, and the explicit algebra for $\Gamma$.

## Sources

- [E. Waisman and J. L. Lebowitz, Mean spherical model integral equation for charged hard spheres. I. Method of solution, J. Chem. Phys. 56 (1972) 3086-3093](https://doi.org/10.1063/1.1677644)
