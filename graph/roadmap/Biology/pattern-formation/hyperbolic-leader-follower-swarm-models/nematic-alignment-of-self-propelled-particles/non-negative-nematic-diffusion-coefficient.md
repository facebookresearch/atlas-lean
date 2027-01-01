# Non-negative nematic diffusion coefficient

This page concerns the coefficient of the diffusion term in the axis equation of the weakly non-local hydrodynamic limit of nematically aligning self-propelled particles. It asks for the sign of this coefficient as the concentration parameter varies.

**Setting.** Self-propelled particles in the plane align nematically with their neighbours, with angular noise of intensity $D>0$, and $\kappa = 1/D$. In the weakly non-local hydrodynamic limit, the equation for the mean axis $\bar\theta$ has the diffusive right-hand side $2k\,\mathcal D\,\nabla_x\cdot\big((\rho_+ + \rho_-)\nabla_x\bar\theta\big)$, where $\rho_\pm$ are the densities of particles moving parallel and anti-parallel to the axis, $k=r^2/8$, and $r>0$ is the fixed constant such that the interaction radius is $\sqrt\varepsilon\,r$.

**Averages and the generalized collision invariant.** Let $Z_\kappa=\int_{\cos\theta>0}e^{-\kappa/\cos\theta}\,d\theta$ and $M_0(\theta)=\frac{1}{Z_\kappa}e^{-\kappa/|\cos\theta|}$. For a function $\varphi$ on $[0,\pi/2]$ let $\langle\varphi\rangle_M=2\int_0^{\pi/2}\varphi(\theta)M_0(\theta)\,d\theta=\frac{2}{Z_\kappa}\int_0^{\pi/2}\varphi(\theta)e^{-\kappa/\cos\theta}\,d\theta$. Let $g$ be the function given for $\theta\in[0,\pi/2]$ by

$$g(\theta)=-\int_0^\theta\frac{\int_\beta^{\pi/2}\sin2\alpha\,\exp\big(-\frac{\kappa}{\cos\alpha}\big)\,d\alpha}{\cos^2\beta\,\exp\big(-\frac{\kappa}{\cos\beta}\big)}\,d\beta.$$

Let

$$d_2=\frac{\langle g\,\frac{\sin}{\cos}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad \mu=\frac1\kappa\,\frac{\langle g\sin\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M},\qquad d_3=2\,\frac{\langle g\,\frac{\sin^3}{\cos^3}\rangle_M}{\langle g\,\frac{\sin}{\cos^2}\rangle_M}.$$

**Lemma.** Let $\mathcal D = d_2 + d_3 - \mu - \frac2\kappa$ be the diffusion coefficient of the weakly non-local limit. Then $\mathcal D \ge 0$ for all $\kappa \ge 0$.

## Sources

- Pierre Degond, Angelika Manhart and Hui Yu, "A continuum model for nematic alignment of self-propelled particles", arXiv:1509.03124 (2015), Definition 3.1, Lemma 5.4, <https://doi.org/10.48550/arXiv.1509.03124>.
