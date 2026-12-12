# Long-Time Convergence of the Adaptive Biasing Force Method

For overdamped adaptive biasing force dynamics, where the bias is the running conditional mean of the local mean force, the law of the process converges exponentially fast in relative entropy to the biased equilibrium that is uniform in the collective variable, and the bias converges to the mean force.

Let $D=\mathbb{T}^n$ with $\mathbb{T}=\mathbb{R}/\mathbb{Z}$, write $x=(x_1,x_2)\in\mathbb{T}\times\mathbb{T}^{n-1}$, let $\xi(x)=x_1$, $\beta>0$ and $V\in C^\infty(\mathbb{T}^n)$. The mean force is $A'(z)=\int\partial_1V(z,x_2)e^{-\beta V(z,x_2)}dx_2\big/\int e^{-\beta V(z,x_2)}dx_2$, and the biased equilibrium is $\psi_\infty\propto e^{-\beta(V-A\circ\xi)}$, whose $\xi$-marginal is uniform on $\mathbb{T}$. The ABF Fokker-Planck equation for a probability density $\psi(t,x)$ is

$$
\partial_t\psi=\operatorname{div}\big(\nabla(V-A_t\circ\xi)\,\psi+\beta^{-1}\nabla\psi\big),\qquad A_t'(z)=\frac{\int\partial_1V(z,x_2)\,\psi(t,z,x_2)\,dx_2}{\psi^{\xi}(t,z)},
$$

where $\psi^\xi(t,z)=\int\psi(t,z,x_2)\,dx_2$; it is the law of $dX_t=-\nabla(V-A_t\circ\xi)(X_t)\,dt+\sqrt{2\beta^{-1}}\,dW_t$. Let $\rho>0$ be a constant such that the conditional measures $\propto e^{-\beta V(z,x_2)}dx_2$ satisfy a logarithmic Sobolev inequality with constant $\rho$ uniformly in $z\in\mathbb{T}$ (such $\rho$ exists by the Holley-Stroock perturbation lemma), and let $\psi$ be a smooth positive solution with smooth positive initial density $\psi_0$. Then:

(a) $\psi^\xi$ solves the heat equation $\partial_t\psi^\xi=\beta^{-1}\partial_z^2\psi^\xi$ on $\mathbb{T}$, so $\psi^\xi(t)\to1$ exponentially fast.

(b) There are constants $C<\infty$ and $\kappa>0$, depending only on $\beta$, $\rho$, $\|\partial_1\nabla_{x_2}V\|_{L^\infty}$, the logarithmic Sobolev constant of the uniform measure on $\mathbb{T}$, and $\psi_0$, such that for all $t\ge0$

$$
\int_{\mathbb{T}^n}\psi(t)\log\frac{\psi(t)}{\psi_\infty}\,dx\le Ce^{-\kappa t},\qquad \int_{\mathbb{T}}\big|A_t'(z)-A'(z)\big|^2\psi^{\xi}(t,z)\,dz\le Ce^{-\kappa t}.
$$

## Context

Adaptive biasing force is a widely used enhanced-sampling method for free-energy profiles in molecular simulation; this theorem shows that the adaptive bias flattens the free-energy landscape at an exponential rate set by the sampling difficulty of the orthogonal degrees of freedom, not by the barrier along the collective variable.

## Depends on

- [Coarea Formula Representation of the Mean Force](coarea-local-mean-force.md)

## Proof depends on

- [Coarea Formula Representation of the Mean Force](coarea-local-mean-force.md)

## Expansion

For $\xi(x)=x_1$ the local mean force is $\partial_1V$, so by the coarea page $A'$ is its conditional expectation. Integrating the Fokker-Planck equation in $x_2$ and using the definition of $A_t'$, the drift terms cancel and the marginal satisfies the heat equation, giving (a). The total entropy splits into the macroscopic entropy of $\psi^\xi$ relative to the uniform measure and a microscopic entropy of the conditional densities; differentiating the latter in time and using the conditional logarithmic Sobolev inequality, the bounded coupling $\|\partial_1\nabla_{x_2}V\|_{L^\infty}$ and the exponential decay of the macroscopic part gives a Gronwall inequality with exponential decay. The bias error is controlled by the microscopic entropy through a Csiszar-Kullback or transport inequality applied to the conditional laws. The prerequisites are logarithmic Sobolev inequalities and the Holley-Stroock lemma, entropy dissipation identities for Fokker-Planck equations, well-posedness of the nonlinear ABF equation, and Gronwall's lemma.

## Sources

- T. Lelievre, M. Rousset, G. Stoltz, Long-time convergence of an adaptive biasing force method, Nonlinearity 21 (2008) 1155-1181. [doi:10.1088/0951-7715/21/6/001](https://doi.org/10.1088/0951-7715/21/6/001)
- E. Darve, A. Pohorille, Calculating free energies using average force, J. Chem. Phys. 115 (2001) 9169-9183. [doi:10.1063/1.1410978](https://doi.org/10.1063/1.1410978)
