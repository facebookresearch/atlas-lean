# Miller Semiclassical Transition-State Theory

Semiclassical transition-state theory writes the cumulative reaction probability as $N(E)=\sum_{\mathbf n}[1+e^{2\theta(\mathbf n,E)}]^{-1}$, with the barrier-penetration integral $\theta$ obtained by inverting a perturbative saddle-point energy formula; in the harmonic limit it reproduces the parabolic-barrier rate.

Consider a reactive system with $F\ge 1$ bound modes at the saddle point, harmonic frequencies $\omega_k>0$ ($k=1,\dots,F$), and one unbound mode with imaginary frequency $i|\omega_F|$, $|\omega_F|>0$. Let $V_0$ be the saddle energy, $x_{kl}$ ($k\le l$) the real anharmonic constants of the bound modes, $y_k\in\mathbb{R}$ the bound–unbound coupling constants and $x_{FF}\in\mathbb{R}$ the unbound diagonal constant, in the sign convention in which the second-order energy expression, after the substitution $n_F+\tfrac12\mapsto i\theta/\pi$, reads

$$
E=E^\ddagger(\mathbf n)-\hbar\Omega_F(\mathbf n)\frac{\theta}{\pi}-x_{FF}\frac{\theta^2}{\pi^2},
$$

where $\mathbf n\in\mathbb{Z}_{\ge 0}^F$, $E^\ddagger(\mathbf n)=V_0+\sum_k\hbar\omega_k(n_k+\tfrac12)+\sum_{k\le l}x_{kl}(n_k+\tfrac12)(n_l+\tfrac12)$ and $\hbar\Omega_F(\mathbf n)=\hbar|\omega_F|+\sum_ky_k(n_k+\tfrac12)$. Let $Q_r>0$ be the reactant partition function with the same energy zero and $\beta=1/(k_BT)>0$.

**Statement.** (i) For $\mathbf n$ with $\Omega_F(\mathbf n)>0$ and $\Delta E=E^\ddagger(\mathbf n)-E$ satisfying $(\hbar\Omega_F)^2+4x_{FF}\Delta E>0$, the branch of the solution continuous with the harmonic one is

$$
\theta(\mathbf n,E)=\frac{\pi\Delta E}{\hbar\Omega_F(\mathbf n)}\cdot\frac{2}{1+\sqrt{1+4x_{FF}\Delta E/(\hbar\Omega_F(\mathbf n))^2}},
$$

and the semiclassical cumulative reaction probability and thermal rate are $N(E)=\sum_{\mathbf n}\big[1+e^{2\theta(\mathbf n,E)}\big]^{-1}$ and $k(T)=(2\pi\hbar Q_r)^{-1}\int N(E)e^{-\beta E}\,dE$.

(ii) Harmonic limit: if all $x_{kl}$, $y_k$ and $x_{FF}$ vanish, then $\theta=\pi(E^\ddagger(\mathbf n)-E)/(\hbar|\omega_F|)$, and for $u=\beta\hbar|\omega_F|\in(0,2\pi)$, integrating over $E\in\mathbb{R}$,

$$
k(T)=\frac{k_BT}{2\pi\hbar}\,\frac{Q^\ddagger}{Q_r}\,e^{-\beta V_0}\,\frac{u/2}{\sin(u/2)},\qquad Q^\ddagger=\prod_{k=1}^{F}\frac{1}{2\sinh(\beta\hbar\omega_k/2)} .
$$

## Context

Semiclassical transition-state theory includes multidimensional tunneling and anharmonicity using only second-order perturbative data at the saddle point. Its harmonic limit is separable transition-state theory with the parabolic tunneling factor.

## Depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Proof depends on

- [Wigner Leading-Order Tunneling Correction](wigner-tunneling-correction.md)

## Expansion

Item (i) solves the quadratic $x_{FF}t^2+\hbar\Omega_Ft-\Delta E=0$ for $t=\theta/\pi$ and rationalizes the root that tends to $\Delta E/(\hbar\Omega_F)$ as $x_{FF}\to 0$. For (ii), each term of $N(E)$ is a parabolic transmission probability shifted to the level $E^\ddagger(\mathbf n)$, so Fubini–Tonelli and the parabolic thermal integral give $e^{-\beta E^\ddagger(\mathbf n)}(u/2)/(\beta\sin(u/2))$ per level, and summing the geometric series over $\mathbf n$ yields the product of harmonic partition functions. The deeper part of the theory, deriving the energy expression from good action–angle variables and second-order vibrational perturbation theory at a saddle point, is a missing prerequisite, as are uniform semiclassical transmission through a barrier and summability conditions on the anharmonic constants.

## Sources

- [W. H. Miller, Semi-classical theory for non-separable systems: construction of good action-angle variables for reaction rate constants, Faraday Discuss. Chem. Soc. 62 (1977) 40–46](https://doi.org/10.1039/dc9776200040)
- [W. H. Miller, R. Hernandez, N. C. Handy, D. Jayatilaka and A. Willetts, Ab initio calculation of anharmonic constants for a transition state, with application to semiclassical transition state tunneling probabilities, Chem. Phys. Lett. 172 (1990) 62–68](https://doi.org/10.1016/0009-2614%2890%2987217-f)
