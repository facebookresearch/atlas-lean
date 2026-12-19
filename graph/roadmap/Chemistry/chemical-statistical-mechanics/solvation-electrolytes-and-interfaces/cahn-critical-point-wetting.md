# Cahn Critical-Point Wetting Theorem

In Cahn's square-gradient model of a fluid near a wall with a nonzero surface field, the wall is completely wetted by the preferred phase at all temperatures in an interval below the critical point: Young's inequality becomes an equality there.

Let $\tau=(T_c-T)/T_c\in(0,1)$ and let constants $\kappa,\lambda,m_0,h_1,g>0$ be independent of $\tau$. Let $m=m_0\tau^{1/2}$, let the excess bulk free energy density at coexistence be $\Delta W(\varphi)=\frac{\lambda}{4}(\varphi^2-m^2)^2$, with coexisting bulk phases $\alpha$ at $\varphi=m$ and $\beta$ at $\varphi=-m$, and let the wall free energy per area be $\Phi_s(s)=-h_1s+\frac{g}{2}s^2$. For a bulk phase $\varphi_b\in\{m,-m\}$, define the wall tension

$$
\gamma_{bw}=\inf\left\{\Phi_s(\varphi(0))+\int_0^\infty\left(\frac{\kappa}{2}\varphi'(z)^2+\Delta W(\varphi(z))\right)dz\right\},
$$

the infimum over $\varphi\in H^1_{\mathrm{loc}}([0,\infty))$ with $\varphi(z)\to\varphi_b$ as $z\to\infty$, and the interfacial tension $\gamma_{\alpha\beta}=\int_{-m}^{m}\sqrt{2\kappa\Delta W(u)}\,du$. Then for all $\tau$ these quantities are finite and satisfy Young's inequality $\gamma_{\beta w}\leq\gamma_{\alpha w}+\gamma_{\alpha\beta}$. Moreover, if

$$
h_1>g\,m+\sqrt{\frac{\kappa\lambda}{2}}\,m^2,
$$

which holds for all $\tau\in(0,\tau_w)$ for some $\tau_w>0$ depending only on the constants, then the wall is completely wetted by $\alpha$:

$$
\gamma_{\beta w}=\gamma_{\alpha w}+\gamma_{\alpha\beta},\qquad \gamma_{\alpha\beta}=\frac{2\sqrt{2\kappa\lambda}}{3}m^3>0.
$$

## Context

Cahn's argument predicted that near any critical point of a binary mixture or fluid one phase must completely wet a wall, a universal wetting transition later confirmed experimentally, and it launched the theory of wetting and prewetting transitions.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Modica-Mortola inequality $\frac{\kappa}{2}\varphi'^2+\Delta W(\varphi)\geq\sqrt{2\kappa\Delta W(\varphi)}\lvert\varphi'\rvert$ and approximate heteroclinic profiles give $\gamma_{bw}=\inf_s\big(\Phi_s(s)+\lvert\int_{\varphi_b}^{s}\sqrt{2\kappa\Delta W}\rvert\big)$. Young's inequality follows by concatenating an $\alpha$-wall profile with an $\alpha\beta$ interface placed far from the wall. Under the stated condition, $G(s)=\Phi_s(s)+\int_{-m}^{s}\sqrt{2\kappa\Delta W}$ has $G'(s)=-h_1+gs+\sqrt{\kappa\lambda/2}(m^2-s^2)<0$ on $[-m,m]$, and $\Phi_s$ is decreasing on $(-\infty,-m]$, so the infimum for $\beta$ is $\gamma_{\alpha\beta}$ plus the infimum over $s\geq m$, which equals $\gamma_{\alpha w}$ by the analogous monotonicity for $s\leq m$. The general Cahn scaling argument, in which $\gamma_{\beta w}-\gamma_{\alpha w}$ vanishes like $\tau^{\beta_1}$ while $\gamma_{\alpha\beta}$ vanishes like $\tau^{\mu}$ with $\mu>\beta_1$, requires critical exponent inputs beyond this mean-field model. Prerequisites are one-dimensional calculus of variations in $H^1_{\mathrm{loc}}$, the Modica-Mortola lower bound, and construction of near-optimal profiles.

## Sources

- J. W. Cahn, Critical point wetting, J. Chem. Phys. 66 (1977) 3667-3672. [doi:10.1063/1.434402](https://doi.org/10.1063/1.434402)
