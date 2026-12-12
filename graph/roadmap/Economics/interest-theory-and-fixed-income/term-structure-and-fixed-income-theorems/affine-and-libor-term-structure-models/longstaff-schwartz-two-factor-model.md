# Longstaff-Schwartz two-factor equilibrium term structure

With two independent square-root factors, the short rate and its instantaneous variance are both affine in the factors, and bond prices are exponential-affine in the short rate and its variance with closed-form coefficients.

**Setting.** Under the risk-adjusted measure, independent factors follow $\mathrm{d}X=(\gamma-\delta X)\,\mathrm{d}t+\sqrt{X}\,\mathrm{d}Z_1$ and $\mathrm{d}Y=(\eta-\xi Y)\,\mathrm{d}t+\sqrt{Y}\,\mathrm{d}Z_2$, with $\gamma,\delta,\eta,\xi>0$. The short rate is $r=\alpha X+\beta Y$ and its variance is $V=\alpha^2X+\beta^2Y$, with $\alpha,\beta>0$, $\alpha\ne\beta$.

**Theorem (Longstaff and Schwartz 1992).** The map $(X,Y)\mapsto(r,V)$ is invertible, with

$$
X=\frac{\beta r-V}{\alpha(\beta-\alpha)},\qquad Y=\frac{V-\alpha r}{\beta(\beta-\alpha)},
$$

and $P(t,T)=A_1(\tau)A_2(\tau)\exp\big(-b_1(\tau)X_t-b_2(\tau)Y_t\big)$, $\tau=T-t$, where with $\phi=\sqrt{\delta^2+2\alpha}$,

$$
b_1(\tau)=\frac{2\alpha\big(e^{\phi\tau}-1\big)}{(\phi+\delta)\big(e^{\phi\tau}-1\big)+2\phi},\qquad A_1(\tau)=\left(\frac{2\phi\,e^{(\delta+\phi)\tau/2}}{(\phi+\delta)\big(e^{\phi\tau}-1\big)+2\phi}\right)^{2\gamma},
$$

and $b_2,A_2$ are the same with $(\alpha,\gamma,\delta)$ replaced by $(\beta,\eta,\xi)$ and $\psi=\sqrt{\xi^2+2\beta}$. Substituting the inverse map gives bond prices exponential-affine in $(r,V)$.

**Proof idea.** Independence factorizes the discount factor; each factor is a square-root model priced by the CIR formula with unit volatility and loading $\alpha$ or $\beta$.

## Depends on

- [Affine short-rate model](affine-short-rate-model.md)
- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

- [Cox-Ingersoll-Ross square-root bond price](cir-square-root-bond-price.md)

## Sources

- [F. A. Longstaff and E. S. Schwartz, Interest rate volatility and the term structure: a two-factor general equilibrium model, Journal of Finance 47 (1992), 1259-1282](https://doi.org/10.2307/2328939)
