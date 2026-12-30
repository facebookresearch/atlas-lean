# Smoluchowski first-passage integral with a reflecting wall

Let $\ell<c$ be real, let $U\in C^2([\ell,c];\mathbb R)$ be a potential, and fix inverse temperature $\beta>0$ and friction $\gamma>0$. Put $D=1/(\beta\gamma)$. Suppose $t\in C^2([\ell,c];\mathbb R)$ solves the backward equation for the mean first-passage time, with reflection at $\ell$ and absorption at $c$:

$$
D t''(x)-\frac{U'(x)}{\gamma}t'(x)=-1\quad(\ell<x<c),
\qquad t'(\ell)=0,\qquad t(c)=0.
$$

Then for every starting point $s\in[\ell,c]$,

$$
t(s)=\frac{1}{D}\int_s^c e^{\beta U(y)}
\left(\int_\ell^y e^{-\beta U(x)}\,dx\right)dy.
$$

## Depends on

None.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- P. Hänggi, P. Talkner and M. Borkovec, [*Reaction-rate theory: fifty years after Kramers*](https://www.physik.uni-augsburg.de/theo1/hanggi/Papers/112.pdf#page=41), *Reviews of Modern Physics* 62 (1990), §VII.C, p. 291, Eqs. (7.6) and (7.8) and the boundary conditions between them. The friction $\gamma$ here is their $M\gamma$.
