# Myxobacteria reversals in the nematic limit

This page concerns nematically aligning self-propelled particles that also reverse their direction of motion at rates that depend on the local density, as myxobacteria do. It asks how these reversals change the macroscopic equations for the two directional densities.

**Kinetic model.** Self-propelled particles in the plane move at unit speed in direction $v(\theta) = (\cos\theta,\sin\theta)$. They align *nematically* with their neighbours: a particle turns towards the local mean axis $\bar\theta_f$ (an angle of lines, defined modulo $\pi$ by $\int \sin 2(\theta - \bar\theta_f)\,f\,d\theta = 0$), choosing whichever orientation along the axis is closer, with angular noise of intensity $D>0$. In the hydrodynamic scaling with small parameter $\varepsilon>0$, the one-particle density $f^\varepsilon(x,\theta,t)$ solves

$$\varepsilon\big(\partial_t f^\varepsilon + \nabla_x\cdot(v(\theta)f^\varepsilon)\big) = Q^0_{\rm al}f^\varepsilon, \qquad Q^0_{\rm al}f = \partial_\theta\Big[\operatorname{sign}\!\big(\cos(\theta-\bar\theta_f)\big)\sin(\theta-\bar\theta_f)\,f + D\cos^2(\theta-\bar\theta_f)\,\partial_\theta f\Big],$$

with $\kappa = 1/D$. The equilibria of $Q^0_{\rm al}$ are exactly

$$\bar f_{\rho_+,\rho_-,\bar\theta}(\theta) = M_{\bar\theta}(\theta)\big[\rho_+\mathbf 1_{\cos(\theta-\bar\theta)>0} + \rho_-\mathbf 1_{\cos(\theta-\bar\theta)<0}\big], \qquad M_{\bar\theta}(\theta) = \frac{1}{Z_\kappa}e^{-\kappa/|\cos(\theta-\bar\theta)|},\quad Z_\kappa=\int_{\cos\theta>0}e^{-\kappa/\cos\theta}\,d\theta,$$

parametrized by the densities $\rho_\pm \ge 0$ of particles moving parallel and anti-parallel to the axis $\bar\theta$. As $\varepsilon\to0$, $f^\varepsilon\to\bar f_{\rho_+,\rho_-,\bar\theta}$, and the density equations of the limit are $\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = 0$ and $\partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = 0$. Here $d_1 = \langle\cos\rangle_M = \frac{2}{Z_\kappa}\int_0^{\pi/2}\cos\theta\,e^{-\kappa/\cos\theta}\,d\theta$.

**Reversals.** Each particle reverses its direction of motion, so that $\theta$ becomes $\theta+\pi$, at Poisson random times. The frequency is $\lambda$, a given reversal-rate function, evaluated at the local density of the particles that move in the opposite direction. The reversal frequency is scaled so that reversals act on the macroscopic time scale.

**Proposition.** Adding reversals of direction at density-dependent rates $\lambda(\rho_\pm)$, as in myxobacteria, adds the exchange terms $\pm\big(\lambda(\rho_+)\rho_- - \lambda(\rho_-)\rho_+\big)$ to the density equations. That is, in the limit

$$\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = \lambda(\rho_+)\rho_- - \lambda(\rho_-)\rho_+, \qquad \partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = \lambda(\rho_-)\rho_+ - \lambda(\rho_+)\rho_-.$$

## Sources

- Pierre Degond, Angelika Manhart and Hui Yu, "A continuum model for nematic alignment of self-propelled particles", arXiv:1509.03124 (2015), Definition 3.1, Proposition 6.1, <https://doi.org/10.48550/arXiv.1509.03124>.
