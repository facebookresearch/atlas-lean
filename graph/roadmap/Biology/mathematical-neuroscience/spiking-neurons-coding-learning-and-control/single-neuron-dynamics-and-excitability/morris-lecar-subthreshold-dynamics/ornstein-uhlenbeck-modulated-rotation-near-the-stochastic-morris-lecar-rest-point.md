# Ornstein–Uhlenbeck modulated rotation near the stochastic Morris–Lecar rest point

Consider the stochastic Morris–Lecar neuron $dV_t=f(V_t,W_t)\,dt$, $dW_t=g(V_t,W_t)\,dt+h(V_t,W_t)\,dB_t$, with noise in the potassium gating variable $W$. Assume the input current is in the regime where the deterministic system has a stable focus $(V_{\rm eq},W_{\rm eq})$ inside an unstable limit cycle. Linearizing around the focus, with the diffusion frozen at the equilibrium, gives

$$
dX_t=MX_t\,dt+G\,dB_t,\qquad X_t=(V_t-V_{\rm eq},\,W_t-W_{\rm eq})^\top,
$$

with $M$ having complex eigenvalues $-\lambda\pm i\omega$ ($\lambda>0$, $\omega>0$; equivalently $\operatorname{tr}M=-2\lambda$ and $\det M=\lambda^2+\omega^2$) and $G=\mathrm{diag}(0,\sigma)$ with $\sigma>0$. Take $Q=\begin{pmatrix}-\omega&m_{11}+\lambda\\0&m_{21}\end{pmatrix}$ (the source's choice), which is invertible and satisfies $Q^{-1}MQ=\begin{pmatrix}-\lambda&\omega\\-\omega&-\lambda\end{pmatrix}$, set $B=Q^{-1}GG^\top Q^{-\top}$ and $\tau=\sqrt{\tfrac12\operatorname{tr}B}$, so that $\tau>0$ and $\tau^2=\tfrac12\operatorname{tr}B=-\frac{\sigma^2m_{12}}{2\omega^2m_{21}}$.

**Stochastic averaging (Baxendale–Greenwood).** With $R_s$ the rotation by angle $s$, the rescaled process $U_t=\frac{\sqrt\lambda}{\tau}R_{\omega t/\lambda}Q^{-1}X_{t/\lambda}$, started from a fixed $U_0=x\in\mathbb R^2$ (that is, $X_0=\frac{\tau}{\sqrt\lambda}Qx$), converges in law, in the uniform topology on paths, on every finite interval $[0,t^*]$, along every sequence of such systems (all of $M$, $\lambda$, $\omega$, $\sigma$ may vary) with $\lambda/\omega\to0$, to the standard two-dimensional Ornstein–Uhlenbeck process $dS_t=-S_t\,dt+dB_t$ with the same initial condition $S_0=x$ (Theorem 1 of the source, quoted from Baxendale–Greenwood). Hence, in distribution,

$$
X_t\approx\frac{\tau}{\sqrt\lambda}\,Q\,R_{-\omega t}\,S_{\lambda t}:
$$

subthreshold oscillations are a fixed linear image of a uniform rotation at frequency $\omega$, whose amplitude and phase are modulated by a slow 2D OU process.

## Sources

- Susanne Ditlevsen and Priscilla Greenwood, "The Morris–Lecar neuron model embeds a leaky integrate-and-fire model", *Journal of Mathematical Biology* 67 (2013), 239–259, <https://doi.org/10.1007/s00285-012-0552-7>. Preprint version: arXiv:1108.0073 (2011), Sections 3–4 (linear system (linearsystem), Eqs. (tau2), (dUt), the averaging theorem, Eq. (Xapprox)) and Sections 5–6, <https://doi.org/10.48550/arXiv.1108.0073>.
