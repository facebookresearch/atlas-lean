# Subcritical density–velocity balance laws and the Hayat–Shang source condition

Let $L>0$, with time $t\ge 0$ and position $x\in[0,L]$. The Hayat–Shang density–velocity model is the one-dimensional quasilinear balance law for a positive density $H$ and a positive velocity $V$ given by

$$
\begin{aligned}
\partial_t H+\partial_x(HV)&=0,\\
\partial_t V+V\partial_x V+\partial_x[P(H(t,x),x)]+S(H,V,x)&=0.
\end{aligned}
$$

The potential $P:(0,\infty)\times[0,L]\to\mathbb R$ and source $S:(0,\infty)^2\times[0,L]\to\mathbb R$ are of class $C^2$, with $\partial_H P>0$. Zero velocity is admitted only if $S$ extends to class $C^2$ at every zero velocity that occurs, whether in a rest profile or elsewhere; the source and its derivatives at $V=0$ are then those of the extension. The derivative of the composite $P(H(t,x),x)$ in the equation includes both its arguments; subscripts on $P$ and $S$ below denote partial derivatives. A $C^2$ steady profile $(H_*,V_*)$ is a time-independent solution. It is subcritical if $H_*(x)\partial_H P(H_*(x),x)>V_*(x)^2$ for every $x\in[0,L]$. The source condition at such a profile is

$$
\partial_V S(H_*(x),V_*(x),x)-\frac{V_*(x)\,\partial_H S(H_*(x),V_*(x),x)}{\partial_H P(H_*(x),x)}\ge 0\qquad(x\in[0,L]).
$$

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

None.

## Sources

- A. Hayat and P. Shang, Exponential stability of density-velocity systems with boundary conditions and source term for the $H^2$ norm, J. Math. Pures Appl. 153 (2021), 187–212, doi:10.1016/j.matpur.2021.07.001, HAL hal-02190778v2, Sections 2 and 2.1, equations (2.1)–(2.6) and (2.12).
