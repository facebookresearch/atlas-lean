# Hyperbolicity of the nematic limit system

This page concerns the macroscopic system obtained as the local hydrodynamic limit of nematically aligning self-propelled particles, for the two directional densities and the mean axis angle. It asks what type of system of partial differential equations this is.

**Limit system.** Self-propelled particles in the plane move at unit speed in direction $v(\theta) = (\cos\theta,\sin\theta)$ and align nematically with their neighbours, with angular noise of intensity $D>0$, and $\kappa = 1/D$. We write $v(\theta)^\perp=(-\sin\theta,\cos\theta)$. The formal hydrodynamic limit in the local scaling gives, for the densities $\rho_\pm \ge 0$ of particles moving parallel and anti-parallel to the local mean axis $\bar\theta$ (an angle of lines, defined modulo $\pi$), the system

$$\partial_t\rho_+ + d_1\nabla_x\cdot\big(\rho_+v(\bar\theta)\big) = 0, \qquad \partial_t\rho_- - d_1\nabla_x\cdot\big(\rho_-v(\bar\theta)\big) = 0,$$

$$(\rho_+ + \rho_-)\,\partial_t\bar\theta + d_2(\rho_+ - \rho_-)\big(v(\bar\theta)\cdot\nabla_x\big)\bar\theta + \mu\,v(\bar\theta)^\perp\cdot\nabla_x(\rho_+ - \rho_-) = 0,$$

with

$$d_1 = \langle\cos\rangle_M,\qquad d_2=\frac{\langle g\,\frac{\sin}{\cos}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad \mu=\frac1\kappa\,\frac{\langle g\sin\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M}.$$

**Averages and the generalized collision invariant.** Let $Z_\kappa=\int_{\cos\theta>0}e^{-\kappa/\cos\theta}\,d\theta$ and $M_0(\theta)=\frac{1}{Z_\kappa}e^{-\kappa/|\cos\theta|}$. For a function $\varphi$ on $[0,\pi/2]$ let $\langle\varphi\rangle_M=2\int_0^{\pi/2}\varphi(\theta)M_0(\theta)\,d\theta=\frac{2}{Z_\kappa}\int_0^{\pi/2}\varphi(\theta)e^{-\kappa/\cos\theta}\,d\theta$. Let $g$ be the function given for $\theta\in[0,\pi/2]$ by

$$g(\theta)=-\int_0^\theta\frac{\int_\beta^{\pi/2}\sin2\alpha\,\exp\big(-\frac{\kappa}{\cos\alpha}\big)\,d\alpha}{\cos^2\beta\,\exp\big(-\frac{\kappa}{\cos\beta}\big)}\,d\beta,$$

extended to $\mathbb R/2\pi\mathbb Z$ by $g(-\theta)=-g(\theta)$ and $g(\pi-\theta)=-g(\theta)$.

**Lemma.** Consider the system above for $\rho_+$, $\rho_-$ and $\bar\theta$. This system is hyperbolic but non-conservative.

## Sources

- Pierre Degond, Angelika Manhart and Hui Yu, "A continuum model for nematic alignment of self-propelled particles", arXiv:1509.03124 (2015), Abstract, Definition 3.1, Lemma 4.2, <https://doi.org/10.48550/arXiv.1509.03124>.
