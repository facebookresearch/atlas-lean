# Local hydrodynamic limit of nematic alignment

This page concerns the hydrodynamic scaling of a kinetic model of self-propelled particles in the plane that align nematically with their neighbours through local interactions. It asks which macroscopic equations hold in the limit for the densities of particles moving along and against the mean axis, and for the axis itself.

**Kinetic model.** Self-propelled particles in the plane move at unit speed in direction $v(\theta) = (\cos\theta,\sin\theta)$, and we write $v(\theta)^\perp=(-\sin\theta,\cos\theta)$. They align *nematically* with their neighbours: a particle turns towards the local mean axis $\bar\theta_f$ (an angle of lines, defined modulo $\pi$ by $\int \sin 2(\theta - \bar\theta_f)\,f\,d\theta = 0$, computed at the particle's own position), choosing whichever orientation along the axis is closer, with angular noise of intensity $D>0$. In the hydrodynamic scaling with small parameter $\varepsilon>0$, the one-particle density $f^\varepsilon(x,\theta,t)$ solves

$$\varepsilon\big(\partial_t f^\varepsilon + \nabla_x\cdot(v(\theta)f^\varepsilon)\big) = Q^0_{\rm al}f^\varepsilon, \qquad Q^0_{\rm al}f = \partial_\theta\Big[\operatorname{sign}\!\big(\cos(\theta-\bar\theta_f)\big)\sin(\theta-\bar\theta_f)\,f + D\cos^2(\theta-\bar\theta_f)\,\partial_\theta f\Big],$$

with $\kappa = 1/D$. The equilibria of $Q^0_{\rm al}$ are exactly

$$\bar f_{\rho_+,\rho_-,\bar\theta}(\theta) = M_{\bar\theta}(\theta)\big[\rho_+\mathbf 1_{\cos(\theta-\bar\theta)>0} + \rho_-\mathbf 1_{\cos(\theta-\bar\theta)<0}\big], \qquad M_{\bar\theta}(\theta) = \frac{1}{Z_\kappa}e^{-\kappa/|\cos(\theta-\bar\theta)|},\quad Z_\kappa=\int_{\cos\theta>0}e^{-\kappa/\cos\theta}\,d\theta,$$

parametrized by the densities $\rho_\pm \ge 0$ of particles moving parallel and anti-parallel to the axis $\bar\theta$. The set of equilibria is three-dimensional although only mass is conserved. (So $\int_{\cos(\theta-\bar\theta)>0}M_{\bar\theta}=\int_{\cos(\theta-\bar\theta)<0}M_{\bar\theta}=1$.)

**Averages and the generalized collision invariant.** For a function $\varphi$ on $[0,\pi/2]$ let $\langle\varphi\rangle_M=2\int_0^{\pi/2}\varphi(\theta)M_0(\theta)\,d\theta=\frac{2}{Z_\kappa}\int_0^{\pi/2}\varphi(\theta)e^{-\kappa/\cos\theta}\,d\theta$. Let $g$ be the function given for $\theta\in[0,\pi/2]$ by

$$g(\theta)=-\int_0^\theta\frac{\int_\beta^{\pi/2}\sin2\alpha\,\exp\big(-\frac{\kappa}{\cos\alpha}\big)\,d\alpha}{\cos^2\beta\,\exp\big(-\frac{\kappa}{\cos\beta}\big)}\,d\beta,$$

extended to $\mathbb R/2\pi\mathbb Z$ by $g(-\theta)=-g(\theta)$ and $g(\pi-\theta)=-g(\theta)$. It solves $\frac{d}{d\theta}\big(\cos^2\theta\,e^{-\kappa/\cos\theta}g'(\theta)\big)=\sin2\theta\,e^{-\kappa/\cos\theta}$, and $g_{\theta_0}(\theta)=g(\theta-\theta_0)$ is the non-trivial generalized collision invariant of the axis $\theta_0$.

**Theorem (formal hydrodynamic limit).** As $\varepsilon \to 0$, $f^\varepsilon \to \bar f_{\rho_+,\rho_-,\bar\theta}$, where

$$\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = 0, \qquad \partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = 0,$$

$$(\rho_+ + \rho_-)\,\partial_t\bar\theta + d_2(\rho_+ - \rho_-)\big(v(\bar\theta)\cdot\nabla_x\big)\bar\theta + \mu\,v(\bar\theta)^\perp\cdot\nabla_x(\rho_+ - \rho_-) = 0,$$

with

$$d_1 = \langle\cos\rangle_M,\qquad d_2=\frac{\langle g\,\frac{\sin}{\cos}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad \mu=\frac1\kappa\,\frac{\langle g\sin\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M}.$$

## Expansion

Integrating the kinetic equation over $\theta$ on each half-circle would give conservation of $\rho_+$ and $\rho_-$ only if the collision operator conserved them, and no third invariant exists for $\bar\theta$. The generalized collision invariants (GCI) fix this: for each axis $\theta_0$ the space of functions $\psi$ with $\int Q^0_{\rm al}(f)\,\psi = 0$ for all $f$ with $\bar\theta_f = \theta_0$ is three-dimensional, spanned by the half-circle indicators $\chi^\pm_{\theta_0}$ and a function $g_{\theta_0}$ solving an elliptic problem. Multiplying by these and passing to the limit yields the two density equations and the axis equation, with coefficients given by averages of $g$ against $M$.

## Sources

- Pierre Degond, Angelika Manhart and Hui Yu, "A continuum model for nematic alignment of self-propelled particles", arXiv:1509.03124 (2015), Theorem 4.1, <https://doi.org/10.48550/arXiv.1509.03124>.
