# Time factors of positive, zero and negative interval wave modes

Let $u$ be a real classical solution of $u_{tt}=c^2u_{xx}$ on an interval $0<x<L$, with $c,L>0$, initial displacement $g$ and velocity $h$. Assume $u$ and its derivatives through order two extend continuously to the ends. Impose the separated real endpoint conditions

$$\alpha_0 u_x(0,t)-\alpha u(0,t)=0,\qquad \beta_0 u_x(L,t)+\beta u(L,t)=0,$$

where neither coefficient pair is zero. Fix a real nonzero spatial eigenfunction $X$ satisfying $-X''=\lambda X$ with these same endpoint conditions. For a spatial profile $v$, set $P_X(v)=\int_0^L vX\,dx/\int_0^L X^2\,dx$, and put $a=P_X(g)$, $d=P_X(h)$. The coefficient $T(t)=P_X(u(\cdot,t))$ is

$$T(t)=\begin{cases}
a\cos(\omega t)+d\,\sin(\omega t)/\omega,&\lambda>0,\quad\omega=c\sqrt{\lambda},\\
a+dt,&\lambda=0,\\
a\cosh(\eta t)+d\,\sinh(\eta t)/\eta,&\lambda<0,\quad\eta=c\sqrt{-\lambda}.
\end{cases}$$

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](../../partial-differential-equations/wave-equation-on-the-line/classical-solution-of-the-wave-equation-on-the-line.md): use the classical wave differential equation on the interval, with its own endpoint conditions.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the modal coefficient uses the real integral pairing and the squared integral norm; no normalization of the eigenfunction is assumed.

## Proof depends on

- [Green's second identity](../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): for a classical solution the spatial eigenfunction projection obeys $T^{\prime\prime}=-c^2\lambda T$: the boundary term $[Xu_x-X^{\prime}u]_0^L$ vanishes since the two trace pairs satisfy the same nontrivial linear equation at each end.
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the time equation is a two-dimensional linear initial-value problem for $(T,T^{\prime})$, with data $(a,d)$. Each displayed expression has those data and solves its equation, which determines the coefficient uniquely.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.2, (6.2.10)–(6.2.14), p. 214 and (6.2.15)–(6.2.17), p. 215: the three separated time factors and the normalization of the two initial-data coefficients. Here the assertion concerns one mode at a time.
