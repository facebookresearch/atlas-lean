# Schrödinger reduction of the cross-replica fluctuation equation

Let $g>1$, let $\phi(x)=\tanh x$, and let $\Delta:\mathbb R\to\mathbb R$ be the stationary decaying dynamical mean-field autocovariance of the Sompolinsky–Crisanti–Sommers network, measured for the field entering $\phi$ (the postsynaptic field multiplied by $g$). Thus $\Delta$ is continuous and even, $\Delta_0=\Delta(0)>0$, and $0<\Delta(\tau)<\Delta_0$ for $\tau\ne0$. For real $c\in[-\Delta_0,\Delta_0]$, let $(X_c,Y_c)$ be a centered Gaussian pair with both variances $\Delta_0$ and covariance $c$, allowing degeneration at the endpoints. Define $C(c;\Delta_0)=\mathbb E[\phi(X_c)\phi(Y_c)]$ and

$$
K(\tau)=\mathbb E[\phi'(X_{\Delta(\tau)})\phi'(Y_{\Delta(\tau)})].
$$

For $\tau\ne0$, the derivative of $C(c;\Delta_0)$ with respect to $c$ at $c=\Delta(\tau)$ is $K(\tau)$. At $\tau=0$, $K(0)=\mathbb E[\phi'(Z)^2]$ for $Z\sim\mathcal N(0,\Delta_0)$; this is both the limit of $K(\tau)$ as $\tau\to0$ and the left derivative of $C(c;\Delta_0)$ at $c=\Delta_0$.

Let $u\in H^2_{\mathrm{loc}}(\mathbb R^2;\mathbb C)$, meaning that $u$ and its weak derivatives through order two are locally square-integrable. Set $s=t_1+t_2$, $\tau=t_1-t_2$, and $v(s,\tau)=u((s+\tau)/2,(s-\tau)/2)$. Then

$$
\big[(1+\partial_{t_1})(1+\partial_{t_2})-g^2 K(t_1-t_2)\big]u=0
$$

holds almost everywhere if and only if

$$
\big[\partial_s^2+2\partial_s-\partial_\tau^2+1-g^2K(\tau)\big]v=0
$$

holds almost everywhere, with the weak derivatives of $v\in H^2_{\mathrm{loc}}(\mathbb R^2;\mathbb C)$. For separated solutions let the lag operator $\mathcal H=-\frac{d^2}{d\tau^2}+1-g^2K(\tau)$ act on $L^2(\mathbb R,d\tau;\mathbb C)$ with domain $H^2(\mathbb R;\mathbb C)$, the space of square-integrable functions with square-integrable weak derivatives through order two. For $r\in\mathbb C$ and nonzero $\psi$ in that domain, $v(s,\tau)=e^{rs}\psi(\tau)$ solves the latter equation if and only if $\mathcal H\psi=-r(r+2)\psi$.

## Depends on

- [Newtonian potential ODE and unique decaying autocorrelation of SCS DMFT](scs-autocorrelation-newton-potential-equation.md)

## Proof depends on

- [Gaussian differentiation in the off-diagonal covariance](gaussian-off-diagonal-covariance-derivative.md)

## Sources

- A. Crisanti and H. Sompolinsky, "Path integral approach to random neural networks," Physical Review E 98(6), 062120 (2018), doi:10.1103/PhysRevE.98.062120, Appendix C, Eqs. (C3) and (C8); Section IV C, Eqs. (90)–(91); Section V A, Eqs. (101)–(105); and Section V B, Eq. (113).
