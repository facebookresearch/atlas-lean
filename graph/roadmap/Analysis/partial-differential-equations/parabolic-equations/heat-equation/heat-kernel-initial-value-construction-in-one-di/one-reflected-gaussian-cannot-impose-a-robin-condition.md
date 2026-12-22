# The even and odd heat images do not impose a Robin condition

For heat flow on $x>0$ with diffusivity $k>0$, put $H_t(z)=(4\pi kt)^{-1/2}e^{-z^2/(4kt)}$ for $t>0$. Adding the odd or the even reflected source to the whole-line heat kernel gives

$$G_D(x,y,t)=H_t(x-y)-H_t(x+y),\qquad G_N(x,y,t)=H_t(x-y)+H_t(x+y),\qquad y>0.$$

Then $G_D(0,y,t)=0$ and $\partial_xG_N(0,y,t)=0$. For a real Robin coefficient $\alpha\ne0$, neither $G=G_D$ nor $G=G_N$ satisfies

$$(\partial_x-\alpha)G(0,y,t)=0\qquad\text{for all }y>0,\ t>0.$$

Here $\partial_x$ at zero is the derivative into the positive half-line. So the even or odd continuation does not give a heat kernel for this Robin condition. This says nothing about whether a Robin heat kernel exists.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): take one spatial dimension and replace time by $kt$ to obtain $H_t$.
- [Reflected heat kernels on the positive half-line](boundary-forcing-for-half-line-heat-flow/reflected-heat-kernels-on-the-positive-half-line.md)

## Proof depends on

- [Derivative of the Gaussian](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md) and [The heat kernel is positive](../heat-kernel-pos.md): from $H_t^\prime(z)=-zH_t(z)/(2kt)$ and evenness, $G_D(0,y,t)=0$ and $\partial_xG_D(0,y,t)=yH_t(y)/(kt)>0$, while $\partial_xG_N(0,y,t)=0$ and $G_N(0,y,t)=2H_t(y)$. So $(\partial_x-\alpha)G_D(0,y,t)=yH_t(y)/(kt)\ne0$ and $(\partial_x-\alpha)G_N(0,y,t)=-2\alpha H_t(y)\ne0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=119), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.3)–(3.2.7), pp. 106–107 (free Gaussian and its even and odd images); §3.2.2, Remark 3.2.1(c), p. 109 (the continuation construction does not give the Robin kernel).
