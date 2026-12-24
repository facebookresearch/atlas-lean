# Physical-time Hölder blow-up from a rescaled temperature increment

Let $c_l,c_\omega:[0,\infty)\to\mathbb R$ be continuous. Suppose that for some $\ell>0$, $w<0$, and $M,\kappa>0$, one has $|c_l(\tau)-\ell|+|c_\omega(\tau)-w|\le M e^{-\kappa\tau}$ for all $\tau\ge0$. Set $\gamma=(\ell+2w)/\ell$ and assume $0<\gamma<1$. Define

$$
\begin{aligned}
C_l(\tau)&=\exp\left(-\int_0^\tau c_l(s)\,ds\right), & C_\omega(\tau)&=\exp\left(\int_0^\tau c_\omega(s)\,ds\right),\\
C_\theta(\tau)&=\exp\left(\int_0^\tau (c_l(s)+2c_\omega(s))\,ds\right), & t(\tau)&=\int_0^\tau C_\omega(s)\,ds.
\end{aligned}
$$

Let $\widehat\theta:\mathbb R\times[0,\infty)\to\mathbb R$ satisfy $\liminf_{\tau\to\infty}|\widehat\theta(1,\tau)-\widehat\theta(0,\tau)|>0$, and define $\theta_{\mathrm{phy}}(y,t(\tau))=C_\theta(\tau)^{-1}\widehat\theta(y/C_l(\tau),\tau)$. Then $T=\lim_{\tau\to\infty}t(\tau)$ is finite and, for every $\gamma<\beta\le1$,

$$
\liminf_{t\uparrow T}(T-t)^{2(\beta-\gamma)/(1-\gamma)}[\theta_{\mathrm{phy}}(\cdot,t)]_\beta>0,
$$

where $[f]_\beta=\sup_{y,z\in\mathbb R,\ y\ne z}|f(y)-f(z)|/|y-z|^\beta$ is the Hölder seminorm, with the Lipschitz convention at $\beta=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Chen, T. Y. Hou, and D. Huang, "Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations", Ann. PDE 8 (2022), Article 24, doi:10.1007/s40818-022-00140-7, §6.3, equation (6.16), and §6.3.1, equation (6.17) and the ensuing lower-bound argument; arXiv:2106.05422v2.
