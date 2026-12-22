# Scalar conservation law with total-mass velocity and boundary flux feedback

Fix a continuously differentiable velocity function $\lambda:\mathbb R\to(0,\infty)$, a reference density $\bar\rho\in\mathbb R$, a feedback gain $k\in\mathbb R$, and an initial profile $\rho_0\in C^1([0,1];\mathbb R)$. For a continuously differentiable real-valued density $\rho$ on $[0,\infty)\times[0,1]$, define its total mass $W$, inflow flux $u$, and measured outflow flux $y$ by

$$
W(t)=\int_0^1\rho(t,x)\,dx,\qquad u(t)=\lambda(W(t))\rho(t,0),\qquad y(t)=\lambda(W(t))\rho(t,1).
$$

A classical trajectory of the closed loop satisfies

$$
\partial_t\rho(t,x)+\partial_x\bigl(\lambda(W(t))\rho(t,x)\bigr)=0
$$

for $t>0$ and $0<x<1$, starts from $\rho(0,x)=\rho_0(x)$ for $x\in[0,1]$, and obeys

$$
u(t)-\bar\rho\lambda(\bar\rho)=k\bigl(y(t)-\bar\rho\lambda(\bar\rho)\bigr)
$$

for every $t>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-M. Coron and Z. Wang, "Output feedback stabilization for a scalar conservation law with a nonlocal velocity", SIAM Journal on Mathematical Analysis 45 (2013), 2646–2665, doi:10.1137/120902203, arXiv:1301.6594v1, Section 1, equations (1.1)–(1.6).
