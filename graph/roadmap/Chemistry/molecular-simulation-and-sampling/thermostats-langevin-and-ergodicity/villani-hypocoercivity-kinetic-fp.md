# Villani Hypocoercivity for the Kinetic Fokker-Planck Equation

The Langevin semigroup converges exponentially fast to equilibrium in the weighted Sobolev space $H^1(\mu)$, although its generator is not coercive, provided the configurational Gibbs measure satisfies a Poincare inequality and the Hessian of the potential is controlled by its gradient.

Let $d \ge 1$, $\gamma > 0$, and let $V \in C^2(\mathbb{R}^d)$ with $\int_{\mathbb{R}^d} e^{-V(q)}\, dq < \infty$. Define the probability measures $\nu(dq) = Z_V^{-1} e^{-V(q)}\, dq$ on $\mathbb{R}^d$ and $\mu(dq\,dp) = Z^{-1} e^{-V(q) - |p|^2/2}\, dq\, dp$ on $\mathbb{R}^{2d}$. Assume:

1. (Poincare inequality) there is $C_P > 0$ such that $\int g^2 \, d\nu - \left(\int g\, d\nu\right)^2 \le C_P \int |\nabla g|^2 \, d\nu$ for every $g \in H^1(\nu)$;
2. (Hessian control) there is $c > 0$ such that $|\nabla^2 V(q)| \le c\,(1 + |\nabla V(q)|)$ for all $q \in \mathbb{R}^d$, where $|\cdot|$ is the operator norm.

Let

$$
\mathcal{L} = p \cdot \nabla_q - \nabla V(q) \cdot \nabla_p + \gamma\left(\Delta_p - p \cdot \nabla_p\right)
$$

be the generator of the Langevin dynamics, acting on observables, and let $(e^{t\mathcal{L}})_{t \ge 0}$ be the associated Markov semigroup on $L^2(\mu)$. Equip $H^1(\mu)$ with the norm $\|h\|_{H^1(\mu)}^2 = \int \left(h^2 + |\nabla_q h|^2 + |\nabla_p h|^2\right) d\mu$.

Then there exist constants $C \ge 1$ and $\lambda > 0$, depending only on $d$, $\gamma$, $C_P$ and $c$, such that for every $h \in H^1(\mu)$ and every $t \ge 0$,

$$
\left\| e^{t\mathcal{L}} h - \int h\, d\mu \right\|_{H^1(\mu)} \le C e^{-\lambda t} \left\| h - \int h \, d\mu \right\|_{H^1(\mu)} .
$$

## Context

The Langevin generator is dissipative only in the momentum directions, so naive energy estimates give no decay; hypocoercivity shows that the antisymmetric transport part transfers dissipation to positions. This theorem is the prototype of quantitative convergence-to-equilibrium results for kinetic equations and stochastic thermostats.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $\mathcal{L} = -A^*A + B$ with $A = \sqrt{\gamma}\,\nabla_p$ and $B = p\cdot\nabla_q - \nabla V\cdot\nabla_p$ antisymmetric in $L^2(\mu)$, and compute the commutator $C = [A, B] = \sqrt{\gamma}\,\nabla_q$. Introduce the twisted norm $\|h\|^2 + a\|Ah\|^2 + 2b\langle Ah, Ch\rangle + c\|Ch\|^2$ with $a \gg b \gg c > 0$ and $b^2 < ac$, equivalent to the $H^1(\mu)$ norm. Differentiating along the semigroup and using the Hessian control to bound the commutator $[C, B]$, which involves $\nabla^2 V$, shows the twisted norm decreases at a rate bounded below by a multiple of $\|Ah\|^2 + \|Ch\|^2$. The Poincare inequality for $\nu$ and the Gaussian Poincare inequality in $p$ convert this into exponential decay for mean-zero $h$. Prerequisites include the construction of the semigroup on $H^1(\mu)$, Poincare inequalities for product measures, and weighted estimates of the form $\int |\nabla V|^2 g^2 d\nu \lesssim \|g\|_{H^1(\nu)}^2$.

## Sources

- [C. Villani, Hypocoercivity, Mem. Amer. Math. Soc. 202 (2009) no. 950](https://doi.org/10.1090/S0065-9266-09-00567-5)
- [F. Herau, F. Nier, Isotropic hypoellipticity and trend to equilibrium for the Fokker-Planck equation with a high-degree potential, Arch. Ration. Mech. Anal. 171 (2004) 151-218](https://doi.org/10.1007/s00205-003-0276-3)
