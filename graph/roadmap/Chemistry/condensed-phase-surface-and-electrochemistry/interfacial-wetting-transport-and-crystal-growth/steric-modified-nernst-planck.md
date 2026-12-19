# Bikerman–Eigen–Wicke Steric Modified Poisson–Nernst–Planck Transport

Adding the lattice-gas excluded-volume entropy to ionic chemical potentials gives modified Nernst–Planck fluxes whose equilibrium is the Bikerman distribution, which caps every ion concentration below $1/a^3$, while the total free energy remains nonincreasing in time.

Let $\Omega\subset\mathbb{R}^3$ be a bounded domain with smooth boundary, $a>0$ the ion size, $k_BT>0$ the thermal energy, $e>0$ the elementary charge, $\varepsilon>0$ the permittivity, and consider a $z{:}z$ electrolyte ($z>0$) with cation and anion concentrations $c_\pm>0$, valences $\pm z$ and diffusivities $D_\pm>0$. Assume $s:=1-a^3(c_++c_-)>0$. The excess chemical potentials are

$$
\mu_\pm=k_BT\ln(a^3c_\pm)\pm ze\phi-k_BT\ln s,
$$

and the modified Poisson–Nernst–Planck system is $\partial_tc_\pm+\nabla\cdot J_\pm=0$, $-\nabla\cdot(\varepsilon\nabla\phi)=ze(c_+-c_-)$, with

$$
J_\pm=-\frac{D_\pm c_\pm}{k_BT}\nabla\mu_\pm=-D_\pm\left[\nabla c_\pm\pm c_\pm\nabla\frac{ze\phi}{k_BT}+\frac{a^3c_\pm\nabla(c_++c_-)}{1-a^3(c_++c_-)}\right].
$$

(i) Equilibrium. Against a bulk reservoir at $\phi=0$ with $c_\pm=c_0$ and $\nu=2a^3c_0\in(0,1)$, the conditions that $\mu_\pm$ be constant are satisfied exactly by the Bikerman distribution, with $u=ze\phi/(k_BT)$,

$$
c_\pm=\frac{c_0\,e^{\mp u}}{1+2\nu\sinh^2(u/2)} ,
$$

and for every real $u$ this satisfies $a^3c_\pm<1$ and $a^3(c_++c_-)<1$, with $a^3c_\mp\to1$ as $u\to\pm\infty$. (ii) Dissipation. For a smooth solution with $c_\pm>0$ and $s>0$ on $\overline\Omega$, no-flux conditions $J_\pm\cdot n=0$ and a constant boundary potential $\phi=\phi_b$ on $\partial\Omega$, the free energy

$$
F=\int_\Omega\Big[k_BT\sum_\pm c_\pm\ln(a^3c_\pm)+\frac{k_BT}{a^3}\,s\ln s+\frac{\varepsilon}{2}|\nabla\phi|^2\Big]dx
$$

satisfies $dF/dt=-\int_\Omega\sum_\pm D_\pm c_\pm|\nabla\mu_\pm|^2/(k_BT)\,dx\le0$.

## Context

Steric modifications of Poisson–Nernst–Planck theory describe ion crowding at electrodes under large voltages, ionic liquids and concentrated electrolytes, where the dilute Gouy–Chapman theory predicts unphysical concentrations.

## Depends on

None.

## Proof depends on

None.

## Expansion

The flux formula is the chain rule applied to $\nabla\mu_\pm$, using $\nabla\ln s=-a^3\nabla(c_++c_-)/s$. For (i), constancy of $\mu_\pm$ gives $c_\pm=c_0e^{\mp u}s/(1-\nu)$; summing and solving the resulting linear equation for $s$ yields $s=(1-\nu)/(1-\nu+\nu\cosh u)$, hence the Bikerman formula after $\cosh u-1=2\sinh^2(u/2)$, and the bounds reduce to $0<1-\nu+\nu e^{\pm u}/2$. For (ii), the variational derivative of the entropic part with respect to $c_\pm$ is $k_BT\ln(a^3c_\pm)-k_BT\ln s$, the time derivative of the electrostatic energy equals $\int\phi\,\partial_t(ze(c_+-c_-))$ because the boundary term $\phi_b\,\frac{d}{dt}\int_{\partial\Omega}\varepsilon\partial_n\phi$ vanishes by Gauss's law and conservation of total charge under no-flux conditions, and integrating by parts with $J_\pm\cdot n=0$ gives the dissipation identity. Prerequisites are smooth well-posedness and positivity preservation for the cross-diffusion system, the divergence theorem with these boundary conditions, and the variational calculus of the free energy.

## Sources

- [M. Eigen, E. Wicke, The thermodynamics of electrolytes at higher concentration, J. Phys. Chem. 58 (1954) 702–714](https://doi.org/10.1021/j150519a007)
- [M. S. Kilic, M. Z. Bazant, A. Ajdari, Steric effects in the dynamics of electrolytes at large applied voltages. II. Modified Poisson-Nernst-Planck equations, Phys. Rev. E 75 (2007) 021503](https://doi.org/10.1103/PhysRevE.75.021503)
