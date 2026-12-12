# Sumi–Marcus Two-Dimensional Solvent-Controlled ET Rate

In the Sumi–Marcus model the reactant survival probability obeys a diffusion equation in a slow solvent coordinate with a coordinate-dependent sink; the decay is nonexponential in general and interpolates between the transition-state rate for fast solvent and a solvent-controlled rate proportional to $1/\tau_L$.

Let the solvent coordinate $X\in\mathbb{R}$ be an Ornstein–Uhlenbeck process with relaxation time $\tau_L>0$ and stationary density $p_{\mathrm{eq}}(X)=\sqrt{\beta\lambda_o/\pi}\,e^{-\beta\lambda_oX^2}$, where $\lambda_o>0$ is the solvent reorganization energy and $\beta=1/(k_BT)>0$. Let $k:\mathbb{R}\to[0,\infty)$ be a bounded continuous sink. In the Sumi–Marcus model, for vibrational reorganization energy $\lambda_i>0$, vibrational frequency factor $\nu_i>0$ and reaction free energy $\Delta G^\circ$,

$$
k(X)=\nu_i\exp\!\Big(-\beta\frac{(\lambda_i+\Delta G^\circ+\lambda_o-2\lambda_oX)^2}{4\lambda_i}\Big).
$$

The reactant density $P(X,t)$ solves $\partial_tP=\mathcal{L}P-k(X)P$, with $\mathcal{L}P=\tau_L^{-1}\partial_X\big(XP+(2\beta\lambda_o)^{-1}\partial_XP\big)$, and $P(\cdot,0)=p_0$ a probability density. Let $S(t)=\int P(X,t)\,dX$ be the survival probability.

**Statement.**

1. Feynman–Kac: $S(t)=\mathbb{E}\big[\exp\big(-\int_0^tk(X_s)\,ds\big)\big]$ with $X_0\sim p_0$; hence $S$ is nonincreasing, and $S(t)$ is nonincreasing in the sink (replacing $k$ by $k'\ge k$ lowers $S$).
2. Fast solvent: for $p_0=p_{\mathrm{eq}}$ and each $t\ge 0$, $S(t)\to e^{-\langle k\rangle t}$ as $\tau_L\to 0$, where for the Sumi–Marcus sink $\langle k\rangle=\int k\,p_{\mathrm{eq}}=\nu_i\sqrt{\lambda_i/\lambda}\,\exp\big(-\beta(\lambda+\Delta G^\circ)^2/(4\lambda)\big)$ with $\lambda=\lambda_i+\lambda_o$.
3. Frozen solvent: for each $t\ge 0$, $S(t)\to\int p_0(X)e^{-k(X)t}\,dX$ as $\tau_L\to\infty$; this limit is not a single exponential unless $k$ is $p_0$-almost everywhere constant.
4. Solvent control: let $k$ be positive on a nonempty open interval $I$ and let $\langle t\rangle_c=\int_0^\infty S_c(t)\,dt$ be the mean survival time for the sink $ck$. Then as $c\to\infty$, $\langle t\rangle_c$ decreases to $\tau_L\,m_0$, where $m_0$ is the mean first-passage time into $\bar I$ of the unit-relaxation-time process started from $p_0$, so the effective rate becomes proportional to $\tau_L^{-1}$ and independent of the vibrational rate.

## Context

The Sumi–Marcus model explains dynamical solvent effects in electron transfer, where slow solvent relaxation can control rates and produce nonexponential kinetics. The ratio $\lambda_i/\lambda_o$ sets the width of the reactive window in the solvent coordinate and thus the crossover between the regimes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is the Feynman–Kac formula for the killed diffusion, and monotonicity follows from the integrand. For item 2, write $X_s=Y_{s/\tau_L}$ with $Y$ a stationary unit-time Ornstein–Uhlenbeck process; the ergodic theorem gives $\tau_L\int_0^{t/\tau_L}k(Y_u)\,du\to t\langle k\rangle$ almost surely, and bounded convergence passes the limit through the expectation; the closed form is a Gaussian integral after completing the square. Item 3 uses continuity of paths, $X_s\to X_0$ uniformly on $[0,t]$ as $\tau_L\to\infty$, and item 4 uses monotone convergence of killed diffusions to the diffusion absorbed on $\bar I$ together with the time-scaling of the generator by $\tau_L^{-1}$. Prerequisites are the Feynman–Kac representation for unbounded-domain diffusions, the ergodic theorem for the Ornstein–Uhlenbeck process, and the large-killing limit of Schrödinger semigroups.

## Sources

- [H. Sumi and R. A. Marcus, Dynamical effects in electron transfer reactions, J. Chem. Phys. 84 (1986) 4894–4914](https://doi.org/10.1063/1.449978)
