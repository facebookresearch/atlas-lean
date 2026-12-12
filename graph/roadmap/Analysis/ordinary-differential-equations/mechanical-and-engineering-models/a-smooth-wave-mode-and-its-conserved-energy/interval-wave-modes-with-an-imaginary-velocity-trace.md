# Interval wave modes with an imaginary velocity term at one endpoint

Let $c,L>0$ and $\alpha\in\mathbb R$. Consider the complex wave equation $u_{tt}=c^2u_{xx}$ on $0<x<L$, with $u_x(0,t)=0$ and $u_x(L,t)+i\alpha u_t(L,t)=0$. Use the time convention $e^{-ickt}$. All nonzero-frequency modes $u(x,t)=X(x)e^{-ickt}$ are, up to nonzero constant multiples,

$$u(x,t)=\cos(kx)e^{-ickt},\qquad k=\frac{n\pi+\arctan(\alpha c)}{L},\quad n\in\mathbb Z,\ k\ne0.$$

The zero-frequency stationary mode is constant for every $\alpha$. For $\alpha\ne0$ the listed modes and the constant exhaust the nontrivial separated products $X(x)T(t)$. For $\alpha=0$ both ends are Neumann: for a fixed positive spatial frequency $k=n\pi/L$ the time factor can be any combination of $e^{ickt}$ and $e^{-ickt}$; for the constant spatial profile it can be affine in time.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): a classical separated product here has twice continuously differentiable space and time factors, with the indicated endpoint traces.

## Proof depends on

- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): for a nonzero product, evaluate $XT^{\prime\prime}=c^2 X^{\prime\prime}T$ at a time with $T\ne0$, then at a point with $X\ne0$. Thus $X^{\prime\prime}=-k^2X$ and $T^{\prime\prime}=-c^2 k^2 T$ for some possibly complex $k$. Uniqueness of each constant-coefficient first-order system (using real and imaginary parts) shows that for $k\ne0$ the left condition selects $X(x)=C\cos(kx)$, while $T$ is a combination of the two exponentials. For $k=0$, $X$ is constant by the left condition and $T$ is affine; the right condition then says $\alpha T^\prime=0$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $T=e^{-ickt}$ the right trace is $Ck[-\sin(kL)+\alpha c\cos(kL)]e^{-ickt}$. No zero of $\cos(kL)$ solves this, so $\tan(kL)=\alpha c$. Even for complex $k$, exponentiating gives $e^{2ikL}=(1+i\alpha c)/(1-i\alpha c)$, of unit modulus. Thus $k$ is real and the displayed list is exhaustive. For the other exponential replace $k$ by $-k$. If $\alpha\ne0$, both exponentials cannot occur with nonzero coefficients: their independence would require simultaneously $\sin(kL)=0$ and $\alpha c\cos(kL)=0$. If $\alpha=0$ only $\sin(kL)=0$ remains. Each listed product satisfies the PDE and both traces by substitution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=152), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Separation with the velocity-dependent right boundary condition is posed as an exercise in the Problems to §4.2, Problem 9(a–d), printed p. 142.
