# Hatano-Sasa Identity for Transitions between Steady States

For a Markov process driven between nonequilibrium steady states, the exponential of minus the protocol-weighted derivative of the steady-state potential $-\ln p_{\mathrm{ss}}$ averages exactly to one, which yields a second law for excess heat.

Let $X$ be a finite set and $\lambda:[0,\tau]\to\Lambda\subseteq\mathbb{R}$ a $C^{1}$ protocol, $\tau>0$. For each $\lambda\in\Lambda$ let $w_{\lambda}(y\to x)\ge0$, $x\ne y$, be transition rates depending $C^{1}$ on $\lambda$ that define an irreducible continuous-time Markov chain, so that it has a unique stationary distribution $p_{\mathrm{ss}}(\cdot;\lambda)$ with $p_{\mathrm{ss}}(x;\lambda)>0$ for all $x$. Set $\phi(x;\lambda)=-\ln p_{\mathrm{ss}}(x;\lambda)$. Let $(x(t))_{0\le t\le\tau}$ be the time-inhomogeneous chain with rates $w_{\lambda(t)}$ and initial law $p_{\mathrm{ss}}(\cdot;\lambda(0))$, and define

$$
Y=\int_{0}^{\tau}\dot\lambda(t)\,\frac{\partial\phi}{\partial\lambda}\big(x(t);\lambda(t)\big)\,dt .
$$

Then

$$
\mathbb{E}\big[e^{-Y}\big]=1 ,
$$

and hence $\mathbb{E}[Y]\ge0$. Define the excess heat released to the bath (in units of $k_{B}T$) as $\beta Q_{\mathrm{ex}}=\sum_{j}\big[\phi(x_{j}^{-};\lambda(t_{j}))-\phi(x_{j}^{+};\lambda(t_{j}))\big]$, summed over the jumps $x_{j}^{-}\to x_{j}^{+}$ at times $t_{j}\in[0,\tau]$, and $\Delta\phi=\phi(x(\tau);\lambda(\tau))-\phi(x(0);\lambda(0))$. Then $Y=\Delta\phi+\beta Q_{\mathrm{ex}}$ pathwise, so

$$
\mathbb{E}[\Delta\phi]\ge-\beta\,\mathbb{E}[Q_{\mathrm{ex}}] .
$$

If the protocol ends with a holding interval long enough that the law of $x(\tau)$ is $p_{\mathrm{ss}}(\cdot;\lambda(\tau))$ (or in the limit of such holding), $\mathbb{E}[\Delta\phi]$ equals the change $\Delta S$ of the Shannon entropy of the steady states, giving $\Delta S\ge-\beta\,\mathbb{E}[Q_{\mathrm{ex}}]$.

## Context

This identity extends the Jarzynski equality and the Clausius inequality from equilibrium to transitions between nonequilibrium steady states, the basic setting of steady-state thermodynamics for driven chemical and colloidal systems.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $g(x,t)=\mathbb{E}\big[e^{-Y_{t}}\mathbf{1}\{x(t)=x\}\big]$ with $Y_{t}$ the integral up to time $t$. The Feynman-Kac formula shows that $g$ solves the linear system $\partial_{t}g=L_{\lambda(t)}^{\dagger}g-\dot\lambda\,\partial_{\lambda}\phi\,g$ with $g(\cdot,0)=p_{\mathrm{ss}}(\cdot;\lambda(0))$, where $L^{\dagger}$ is the forward (master-equation) operator. Since $L_{\lambda}^{\dagger}p_{\mathrm{ss}}=0$ and $\partial_{t}p_{\mathrm{ss}}(x;\lambda(t))=-\dot\lambda\,\partial_{\lambda}\phi\,p_{\mathrm{ss}}$, the function $p_{\mathrm{ss}}(x;\lambda(t))$ solves the same system, and uniqueness for linear ODEs with continuous coefficients gives $g=p_{\mathrm{ss}}$; summing over $x$ gives the identity. Required sub-lemmas: Feynman-Kac for finite-state chains with a time-dependent killing rate, $C^{1}$ dependence of $p_{\mathrm{ss}}$ on $\lambda$ (from simplicity of the zero eigenvalue), and the telescoping decomposition of $\Delta\phi$ into its continuous and jump parts.

## Sources

- [T. Hatano and S. Sasa, Steady-state thermodynamics of Langevin systems, Phys. Rev. Lett. 86 (2001) 3463-3466](https://doi.org/10.1103/PhysRevLett.86.3463)
