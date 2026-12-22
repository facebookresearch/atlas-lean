# Time factors of positive, zero and negative interval wave modes

Let $c,L>0$ and let $u\colon[0,L]\times\mathbb R\to\mathbb R$ have $u$ and all its partial derivatives through order two continuous on $[0,L]\times\mathbb R$, with $u_{tt}=c^2u_{xx}$ on $(0,L)\times\mathbb R$, initial displacement $u(\cdot,0)=g$ and initial velocity $u_t(\cdot,0)=h$. Impose, for every real $t$, the separated real endpoint conditions

$$\alpha_0 u_x(0,t)-\alpha u(0,t)=0,\qquad \beta_0 u_x(L,t)+\beta u(L,t)=0,$$

where neither coefficient pair is zero. Fix a real nonzero spatial eigenfunction $X\in C^2[0,L]$ satisfying $-X''=\lambda X$ with these same endpoint conditions. For a spatial profile $v$, set $P_X(v)=\int_0^L vX\,dx/\int_0^L X^2\,dx$, and put $a=P_X(g)$, $d=P_X(h)$. For every real $t$, the coefficient $T(t)=P_X(u(\cdot,t))$ is

$$T(t)=\begin{cases}
a\cos(\omega t)+d\,\sin(\omega t)/\omega,&\lambda>0,\quad\omega=c\sqrt{\lambda},\\
a+dt,&\lambda=0,\\
a\cosh(\eta t)+d\,\sinh(\eta t)/\eta,&\lambda<0,\quad\eta=c\sqrt{-\lambda}.
\end{cases}$$

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the classical solution and its derivatives have endpoint traces on the interval; the boundary conditions are those stated here. The page defines $C^k(\overline U)$ for bounded $U$; it is used on $(0,L)\times(-\tau,\tau)$ for each $\tau>0$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the modal coefficient uses the real integral pairing and the squared integral norm; no normalization of the eigenfunction is assumed.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): apply the rule first to $u(x,t)X(x)$ and then to $u_t(x,t)X(x)$ on $[0,L]$. The classical regularity gives both derivatives of the modal coefficient.
- [Green's second identity](../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md), with $n=1$: for a classical solution the spatial eigenfunction projection obeys $T^{\prime\prime}=-c^2\lambda T$: the boundary term $[Xu_x-X^{\prime}u]_0^L$ vanishes since the two trace pairs satisfy the same nontrivial linear equation at each end.
- [Fundamental matrix of a linear system](../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the time equation is a two-dimensional linear initial-value problem for $(T,T^{\prime})$, with data $(a,d)$. Each displayed expression has those data and solves its equation, which determines the coefficient uniquely.

## Related topics

- [Normal modes of a string with fixed ends](../../../../Physics/waves-and-acoustics/standing-waves-and-harmonics/normal-modes-of-a-string-with-fixed-ends.md): the fixed-end string realizes the positive-eigenvalue branch.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.2, (6.2.10)–(6.2.14), p. 214 and (6.2.15)–(6.2.17), p. 215: the three separated time factors and the normalization of the two initial-data coefficients. Here the assertion concerns one mode at a time.
