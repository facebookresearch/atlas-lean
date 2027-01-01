# Weakly non-local limit of nematic alignment

This page concerns the hydrodynamic limit of nematically aligning self-propelled particles when the interaction radius is of the order of the square root of the scaling parameter. It asks how the macroscopic equations for the two directional densities and the mean axis change compared with the local scaling.

**Kinetic model.** Self-propelled particles in the plane move at unit speed in direction $v(\theta) = (\cos\theta,\sin\theta)$, and we write $v(\theta)^\perp=(-\sin\theta,\cos\theta)$. They align *nematically* with their neighbours: a particle turns towards the local mean axis $\bar\theta_f$ (an angle of lines, defined modulo $\pi$ by $\int \sin 2(\theta - \bar\theta_f)\,f\,d\theta = 0$), choosing whichever orientation along the axis is closer, with angular noise of intensity $D>0$. In the hydrodynamic scaling with small parameter $\varepsilon>0$, the one-particle density $f^\varepsilon(x,\theta,t)$ solves

$$\varepsilon\big(\partial_t f^\varepsilon + \nabla_x\cdot(v(\theta)f^\varepsilon)\big) = Q^0_{\rm al}f^\varepsilon, \qquad Q^0_{\rm al}f = \partial_\theta\Big[\operatorname{sign}\!\big(\cos(\theta-\bar\theta_f)\big)\sin(\theta-\bar\theta_f)\,f + D\cos^2(\theta-\bar\theta_f)\,\partial_\theta f\Big],$$

with $\kappa = 1/D$. The equilibria of $Q^0_{\rm al}$ are exactly

$$\bar f_{\rho_+,\rho_-,\bar\theta}(\theta) = M_{\bar\theta}(\theta)\big[\rho_+\mathbf 1_{\cos(\theta-\bar\theta)>0} + \rho_-\mathbf 1_{\cos(\theta-\bar\theta)<0}\big], \qquad M_{\bar\theta}(\theta) = \frac{1}{Z_\kappa}e^{-\kappa/|\cos(\theta-\bar\theta)|},\quad Z_\kappa=\int_{\cos\theta>0}e^{-\kappa/\cos\theta}\,d\theta,$$

parametrized by the densities $\rho_\pm \ge 0$ of particles moving parallel and anti-parallel to the axis $\bar\theta$.

**Averages and the generalized collision invariant.** For a function $\varphi$ on $[0,\pi/2]$ let $\langle\varphi\rangle_M=2\int_0^{\pi/2}\varphi(\theta)M_0(\theta)\,d\theta=\frac{2}{Z_\kappa}\int_0^{\pi/2}\varphi(\theta)e^{-\kappa/\cos\theta}\,d\theta$. Let $g$ be the function given for $\theta\in[0,\pi/2]$ by

$$g(\theta)=-\int_0^\theta\frac{\int_\beta^{\pi/2}\sin2\alpha\,\exp\big(-\frac{\kappa}{\cos\alpha}\big)\,d\alpha}{\cos^2\beta\,\exp\big(-\frac{\kappa}{\cos\beta}\big)}\,d\beta,$$

extended to $\mathbb R/2\pi\mathbb Z$ by $g(-\theta)=-g(\theta)$ and $g(\pi-\theta)=-g(\theta)$. It is the non-trivial generalized collision invariant of the axis $0$. Let

$$d_1 = \langle\cos\rangle_M,\qquad d_2=\frac{\langle g\,\frac{\sin}{\cos}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad \mu=\frac1\kappa\,\frac{\langle g\sin\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M}.$$

In the local scaling, the limit is $f^\varepsilon\to\bar f_{\rho_+,\rho_-,\bar\theta}$, with the density equations $\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = 0$ and $\partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = 0$, and the $\bar\theta$ equation $(\rho_+ + \rho_-)\,\partial_t\bar\theta + d_2(\rho_+ - \rho_-)\big(v(\bar\theta)\cdot\nabla_x\big)\bar\theta + \mu\,v(\bar\theta)^\perp\cdot\nabla_x(\rho_+ - \rho_-) = 0$.

**Weakly non-local interactions.** In the local scaling, the alignment flux $j_f=\int v(2\theta)f\,d\theta$ is evaluated at the particle's own position. In the weakly non-local scaling, the interaction radius is $\sqrt\varepsilon\,r$ for a fixed $r>0$. The axis is computed from $J^\varepsilon_f(x,t)=\int_{-\pi}^{\pi}\int_{|y-x|\le\sqrt\varepsilon r}v(2\theta)f(y,\theta,t)\,dy\,d\theta$ as the angle of lines $\bar\Theta^\varepsilon_f$ with $v(2\bar\Theta^\varepsilon_f)=J^\varepsilon_f/|J^\varepsilon_f|$, and the kinetic equation keeps its $O(\varepsilon)$ correction. Let

$$k=\frac{1}{4\pi r^2}\int_{|\xi|\le r}|\xi|^2\,d\xi=\frac{r^2}{8},\qquad d_3=2\,\frac{\langle g\,\frac{\sin^3}{\cos^3}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad \mathcal D = d_2 + d_3 - \mu - \frac2\kappa.$$

**Theorem (formal weakly non-local limit).** As $\varepsilon\to0$ the density equations are unchanged and the $\bar\theta$ equation acquires the diffusive right-hand side $2k\,\mathcal D\,\nabla_x\cdot\big((\rho_+ + \rho_-)\nabla_x\bar\theta\big)$. That is, $f^\varepsilon \to \bar f_{\rho_+,\rho_-,\bar\theta}$, where

$$\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = 0, \qquad \partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = 0,$$

$$(\rho_+ + \rho_-)\,\partial_t\bar\theta + d_2(\rho_+ - \rho_-)\big(v(\bar\theta)\cdot\nabla_x\big)\bar\theta + \mu\,v(\bar\theta)^\perp\cdot\nabla_x(\rho_+ - \rho_-) = 2k\,\mathcal D\,\nabla_x\cdot\big((\rho_+ + \rho_-)\nabla_x\bar\theta\big).$$

## Sources

- Pierre Degond, Angelika Manhart and Hui Yu, "A continuum model for nematic alignment of self-propelled particles", arXiv:1509.03124 (2015), Definition 3.1, Theorem 5.3, <https://doi.org/10.48550/arXiv.1509.03124>.
