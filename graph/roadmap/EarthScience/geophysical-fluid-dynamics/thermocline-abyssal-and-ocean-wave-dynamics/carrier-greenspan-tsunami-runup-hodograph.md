# Carrier–Greenspan tsunami run-up hodograph theorem

A hodograph transformation turns the one-dimensional nonlinear shallow-water equations on a uniformly sloping beach into a linear equation on a fixed domain, giving exact non-breaking waves, an exact breaking criterion and the exact maximum run-up.

## Statement

Scale horizontal lengths by $l$, vertical lengths by $\alpha l$ (with $\alpha$ the beach slope), time by $\sqrt{l/(\alpha g)}$ and velocity by $\sqrt{\alpha gl}$, so that the still-water depth is $x$ for $x>0$. The nonlinear shallow-water equations for the surface elevation $\eta(x,t)$ and depth-averaged velocity $u(x,t)$ are

$$
\partial_tu+u\,\partial_xu+\partial_x\eta=0,\qquad \partial_t\eta+\partial_x\left[(x+\eta)u\right]=0,
$$

on the wetted region $x+\eta>0$. Set $c=\sqrt{x+\eta}$ and introduce $\sigma=4c$, $\lambda=2(u+t)$. Let $\phi(\sigma,\lambda)$ be a smooth solution, for $\sigma\ge 0$, of the linear equation

$$
\partial_\sigma\left(\sigma\,\partial_\sigma\phi\right)-\sigma\,\partial_\lambda^2\phi=0,
$$

regular at $\sigma=0$, and define

$$
u=\frac{\partial_\sigma\phi}{\sigma},\qquad \eta=\frac{\partial_\lambda\phi}{4}-\frac{u^2}{2},\qquad x=\frac{\sigma^2}{16}-\eta,\qquad t=\frac{\lambda}{2}-u .
$$

Then on every region where the Jacobian $\partial(x,t)/\partial(\sigma,\lambda)$ does not vanish, these formulas define a classical solution of the nonlinear shallow-water equations, and conversely every classical solution with $\partial(\sigma,\lambda)/\partial(x,t)\neq 0$ arises this way. The moving shoreline is the fixed line $\sigma=0$, located at $x_s=-\eta_s$. For the standing-wave family $\phi=A\,J_0(\sigma)\cos\lambda$ with $A>0$, the shoreline motion is

$$
\eta_s(\lambda)=-\frac A4\sin\lambda-\frac{A^2}{8}\cos^2\lambda,
$$

near the shoreline the Jacobian satisfies $\partial(x,t)/\partial(\sigma,\lambda)=\frac{\sigma}{16}(1-A\sin\lambda)^2+o(\sigma)$ as $\sigma\to0^+$, so the solution remains a classical (smooth, single-valued) solution near the shoreline for all time if and only if $A<1$, and in that case the maximum run-up and maximum run-down are $\eta_s=A/4$ and $\eta_s=-A/4$.

## Depends on

- [Shallow-water Riemann invariant transport](../nonlinear-shallow-water-equations/shallow-water-riemann-invariant-transpor.md)

## Proof depends on

None.

## Sources

- G. F. Carrier and H. P. Greenspan, Water waves of finite amplitude on a sloping beach, Journal of Fluid Mechanics 4 (1958).
- C. E. Synolakis, The runup of solitary waves, Journal of Fluid Mechanics 185 (1987).
- J. J. Stoker, Water Waves, Interscience, 1957.
