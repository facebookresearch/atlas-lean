# One constant reflected image cannot impose a genuine Robin heat condition

For heat flow on $x>0$ with diffusivity $k>0$, put $H_t(z)=(4\pi kt)^{-1/2}e^{-z^2/(4kt)}$ for $t>0$. In the single-image construction one adds a constant multiple of the reflected source to the whole-line heat kernel:

$$G_C(x,y,t)=H_t(x-y)+C H_t(x+y),\qquad y>0.$$

The odd choice $C=-1$ gives $G_C(0,y,t)=0$ and the even choice $C=1$ gives $\partial_xG_C(0,y,t)=0$. For a real Robin coefficient $\alpha\ne0$, no constant $C$ makes

$$(\partial_x-\alpha)G_C(0,y,t)=0\qquad\text{for all }y>0,\ t>0.$$

Here $\partial_x$ at zero is the derivative into the positive half-line. The obstruction is to this reflected-image construction, not to existence of a Robin heat kernel.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): take one spatial dimension and replace time by $kt$ to obtain $H_t$.

## Proof depends on

- [Derivative of the Gaussian](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md): evenness gives $G_C(0,y,t)=(1+C)H_t(y)$, and $H_t^\prime(z)=-zH_t(z)/(2kt)$ gives $\partial_xG_C(0,y,t)=y(1-C)H_t(y)/(2kt)$. Because $H_t(y)>0$, at fixed $t$ the Robin identity would require $y(1-C)/(2kt)=\alpha(1+C)$ for every $y>0$. Subtract the equations for two distinct source locations: $C=1$. Substitution then forces $\alpha=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.3)–(3.2.7), pp. 106–107 (free Gaussian and its even and odd images); §3.2.2, Remark 3.2.1(c), p. 109 (the continuation construction does not give the Robin kernel). The calculation tests exactly the single reflected Gaussian ansatz.
