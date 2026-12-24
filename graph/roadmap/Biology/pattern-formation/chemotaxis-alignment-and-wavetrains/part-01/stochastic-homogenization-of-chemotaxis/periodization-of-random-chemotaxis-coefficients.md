# Periodization of random chemotaxis coefficients

The stochastically homogenized Keller–Segel system has an effective cell diffusion and an effective chemotactic sensitivity, defined by corrector problems posed on the whole probability space. This page asks whether periodic approximations, solved on periodized samples of the random medium of growing size, recover those coefficients.

**Setting.** $(\Omega,P)$ is a probability space, and $\mathcal T(x)$, $x\in\mathbb R^d$, is a family of invertible measurable maps of $\Omega$ with the following properties:

- $\mathcal T(0)$ is the identity and $\mathcal T(x_1+x_2)=\mathcal T(x_1)\mathcal T(x_2)$;
- $P$ is invariant, $P(\mathcal T^{-1}(x)F)=P(F)$;
- $(x,\omega)\mapsto\mathcal T(x)\omega$ is jointly measurable;
- $\mathcal T$ is ergodic: every measurable $f$ with $f(\mathcal T(x)\omega)=f(\omega)$ $P$-a.s. for each $x$ is $P$-a.s. constant.

The cells' diffusion coefficient and chemotactic sensitivity in the medium are the stationary random fields $\tilde D_u(\mathcal T(x)\omega)$ and $\tilde\chi(\mathcal T(x)\omega)$. Here $\tilde D_u,\tilde\chi$ are measurable functions on $\Omega$ with $0<d_u^0\le\tilde D_u\le d_u^1$ and $0\le\tilde\chi\le\chi^1$ $P$-a.s.

**Effective coefficients.** For $f\in C^1(\Omega)$, the stochastic gradient is $\partial_\omega f(\omega)=\nabla_xf(\mathcal T(x)\omega)|_{x=0}$. The space $L^2_{\rm pot}(\Omega)$ is the closure of $\{\partial_\omega f:f\in C^1(\Omega)\}$ in $L^2(\Omega,P)^d$, and $L^2_{\rm sol}(\Omega)$ is its orthogonal complement. For $\xi\in\mathbb R^d$,

$$
D^*\xi=\int_\Omega\tilde D_u(\omega)\big(\bar u_{1,\xi}+\xi\big)\,dP,\qquad
\chi^*\xi=-\int_\Omega\big(\tilde D_u(\omega)\hat u_{1,\xi}-\tilde\chi(\omega)\xi\big)\,dP,
$$

where the correctors $\bar u_{1,\xi},\hat u_{1,\xi}$ are the potential random fields ($L^2_{\rm pot}(\Omega)$) for which $\tilde D_u(\bar u_{1,\xi}+\xi)$ and $\tilde D_u\hat u_{1,\xi}-\tilde\chi\xi$ are solenoidal ($L^2_{\rm sol}(\Omega)$). These are the effective diffusion and chemotaxis matrices of the homogenized Keller–Segel system.

**Periodized samples.** For $\rho>0$ let $S_\rho=[0,\rho]^d$, and write $z\,(\mathrm{mod}\,S_\rho)$ for the point of $S_\rho$ congruent to $z$ modulo $\rho\mathbb Z^d$. For each $\omega$ define the $S_\rho$-periodic coefficients

$$
D^\rho_{u,\rm per}(z,\omega)=\tilde D_u(\mathcal T(z\,(\mathrm{mod}\,S_\rho))\omega),\qquad
\chi^\rho_{\rm per}(z,\omega)=\tilde\chi(\mathcal T(z\,(\mathrm{mod}\,S_\rho))\omega).
$$

**Cell problems.** Let $e_j$ be the $j$-th unit vector. The cell problems on a sample of size $\rho$ ask for $S_\rho$-periodic $\bar\eta^\rho_j,\hat\eta^\rho_j\in H^1_{\rm per}(S_\rho)$, $j=1,\dots,d$, with

$$
\nabla_z\cdot\big(D^\rho_{u,\rm per}(z,\omega)(\nabla_z\bar\eta^\rho_j+e_j)\big)=0,\qquad
\nabla_z\cdot\big(D^\rho_{u,\rm per}(z,\omega)\nabla_z\hat\eta^\rho_j-\chi^\rho_{\rm per}(z,\omega)e_j\big)=0\quad\text{in }S_\rho.
$$

The effective coefficients that these cell problems give are

$$
D^\rho_{\omega,ij}=\frac1{\rho^d}\int_{S_\rho}\Big(\big(D^\rho_{u,\rm per}\nabla_z\bar\eta^\rho_i\big)_j+D^\rho_{u,\rm per}\,\delta_{ij}\Big)dz,\qquad
\chi^\rho_{\omega,ij}=-\frac1{\rho^d}\int_{S_\rho}\Big(\big(D^\rho_{u,\rm per}\nabla_z\hat\eta^\rho_i\big)_j-\chi^\rho_{\rm per}\,\delta_{ij}\Big)dz,
$$

for $i,j=1,\dots,d$. These coefficients depend on $\omega$.

**Theorem.** The effective coefficients computed by solving the cell problems on periodized samples of size $\rho$ converge to $D^*$ and $\chi^*$, $P$-a.s., as $\rho\to\infty$: $D^\rho_\omega\to D^*$ and $\chi^\rho_\omega\to\chi^*$.

## Sources

- Anastasios Matzavinos, Mariya Ptashnyk, "Stochastic homogenization of the Keller-Segel chemotaxis system", arXiv:1310.3430 (2013), Section 2 (Assumption 1), Section 4 (Definition 6, Eqs. (36)–(38)), Section 5 (Theorem 16), <https://doi.org/10.48550/arXiv.1310.3430>.
