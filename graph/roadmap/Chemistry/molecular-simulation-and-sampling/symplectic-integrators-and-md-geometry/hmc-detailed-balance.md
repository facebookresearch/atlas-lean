# Detailed Balance of Hybrid Monte Carlo

Hybrid Monte Carlo with a volume-preserving reversible integrator, Metropolis acceptance $\min(1,e^{-\beta\Delta H})$ and momentum flip on rejection preserves the canonical density for every step size, and its position chain is reversible with respect to $e^{-\beta V(q)}$.

Let $M$ be symmetric positive definite, $V:\mathbb{R}^d\to\mathbb{R}$ measurable with $\int e^{-\beta V(q)}dq<\infty$ for a fixed $\beta>0$, and $H(q,p)=V(q)+\tfrac12p^{\mathsf T}M^{-1}p$. Let $\pi(dq\,dp)\propto e^{-\beta H(q,p)}dq\,dp$, let $\pi_q(dq)\propto e^{-\beta V(q)}dq$, and let $\gamma=\mathcal N(0,\beta^{-1}M)$. Let $\Psi:\mathbb{R}^{2d}\to\mathbb{R}^{2d}$ be a $C^1$ diffeomorphism with $|\det D\Psi|=1$ and $\rho\circ\Psi\circ\rho=\Psi^{-1}$, where $\rho(q,p)=(q,-p)$; for instance $L\ge1$ steps of velocity Verlet with any step $h>0$. Define the kernel $K$ on $\mathbb{R}^{2d}$ by: from $x$ move to $\Psi(x)$ with probability $\alpha(x)=\min\{1,e^{-\beta(H(\Psi(x))-H(x))}\}$, otherwise to $\rho(x)$. The hybrid Monte Carlo position chain is: from $q$, draw $p\sim\gamma$, apply $K$ to $(q,p)$, and keep the position component.

Theorem. (i) $K=A\,\rho$, where $A$ is the Metropolis kernel with the volume-preserving involutive proposal $F=\rho\circ\Psi$ and acceptance $\alpha$, and $A$ satisfies detailed balance with respect to $\pi$; consequently $\pi K=\pi$. (ii) The position chain has transition kernel

$$
P(q,B)=\int\Bigl[\alpha(q,p)\,\mathbf 1_B\bigl(\Psi_q(q,p)\bigr)+\bigl(1-\alpha(q,p)\bigr)\mathbf 1_B(q)\Bigr]\gamma(dp),
$$

where $\Psi_q$ denotes the position component of $\Psi$, and it satisfies detailed balance with respect to $\pi_q$: $\pi_q(dq)P(q,dq')=\pi_q(dq')P(q',dq)$. Both statements hold for every step size and every number of integrator steps.

## Context

Hybrid Monte Carlo makes molecular-dynamics proposals exact for canonical sampling, so time-step discretization error affects only the acceptance rate and never the sampled distribution. This is why it is used for lattice field theory, Bayesian inference and molecular sampling.

## Depends on

None.

## Proof depends on

None.

## Expansion

The involution $F=\rho\circ\Psi$ satisfies $F\circ F=\mathrm{id}$ by reversibility and preserves volume, so the accepted flux $\int\mathbf 1_B(x)\mathbf 1_C(Fx)\min\{e^{-\beta H(x)},e^{-\beta H(Fx)}\}dx$ is symmetric in $(B,C)$ under the substitution $x=F(z)$, giving detailed balance of $A$; $\rho$ preserves $\pi$ because $H$ is even in $p$, so $K$ preserves $\pi$. For (ii), the flux of accepted position moves from $B$ to $C$ is $\int\mathbf 1_B(q)\mathbf 1_C(q')\min\{e^{-\beta H(q,p)},e^{-\beta H(q',p')}\}\,dq\,dp$ with $(q',p')=\Psi(q,p)$; reversibility gives $\Psi(q',-p')=(q,-p)$, so the substitution $(q,p)\mapsto(q',-p')$, which preserves volume, together with evenness of $H$ in $p$ shows the flux is symmetric in $(B,C)$, while rejections are diagonal. Needed prerequisites are the change-of-variables formula, Fubini's theorem for the momentum average, and Metropolis-Hastings detailed balance for deterministic involutive proposals.

## Sources

- S. Duane, A. D. Kennedy, B. J. Pendleton, D. Roweth, Hybrid Monte Carlo, Phys. Lett. B 195 (1987) 216-222. [doi:10.1016/0370-2693(87)91197-X](https://doi.org/10.1016/0370-2693%2887%2991197-X)
- N. Bou-Rabee, J. M. Sanz-Serna, Geometric integrators and the Hamiltonian Monte Carlo method, Acta Numerica 27 (2018) 113-206. [doi:10.1017/S0962492917000101](https://doi.org/10.1017/S0962492917000101)
