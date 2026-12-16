# The unique monic minimax polynomial on a filled ellipse

Let $c>0$, $u>0$, and let $K\subset\mathbb C$ be the closed filled ellipse with semiaxes $c\cosh u$ on the real axis and $c\sinh u$ on the imaginary axis. For every integer $n\ge1$, among all monic polynomials in $\mathbb C[z]$ of degree $n$ the unique minimizer of $\max_{z\in K}|p(z)|$ is

$$
 Q_n(z)=2^{1-n}c^n T_n(z/c),\qquad \max_K |Q_n|=2^{1-n}c^n\cosh(nu)=:M_n.
$$

Here $T_n$ is the Chebyshev polynomial of the first kind. For the boundary points $z_j=c\cosh(u+i\pi j/n)$, $0\le j<2n$, every monic $p$ of degree $n$ satisfies the exact certificate

$$
 \frac1{2n}\sum_{j=0}^{2n-1}(-1)^j p(z_j)=M_n.
$$

## Depends on

- [Open Bernstein ellipse](../chebyshev-series-and-interpolation/bernstein-ellipse.md): $K$ is $c$ times the closure of the Bernstein ellipse of parameter $e^u$. Its boundary has the parametrization $z=c\cosh(u+i\theta)$.
- [Monic Chebyshev polynomial](chebyshev-monic.md): $T_n(\cos\theta)=\cos(n\theta)$. The polynomial here has complex argument; competitors may have arbitrary complex lower coefficients.

## Proof depends on

- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../complex-analysis/cauchy-theory/maximum-modulus-and-three-circles-theorems/maximum-modulus-principle.md): every competitor is nonconstant, so its maximum modulus on the compact filled ellipse is attained on the boundary, not in its interior. On that boundary $T_n(\cosh(u+i\theta))=\cosh(n(u+i\theta))$: the identity $T_n((w+w^{-1})/2)=(w^n+w^{-n})/2$ holds on $|w|=1$ by the defining cosine identity and hence for all $w\ne0$ after multiplying by $w^n$ and comparing polynomials. The squared modulus on the right at $w=e^{u+i\theta}$ is $\cosh^2(nu)-\sin^2(n\theta)$, so the stated norm of $Q_n$ is attained, with $Q_n(z_j)=(-1)^j M_n$.
- [The monic Chebyshev polynomial is monic](chebyshev-monic-monic.md): the leading coefficient of $T_n$ is $2^{n-1}$, so $Q_n$ is monic. Set $\omega=e^{i\pi/n}$, so $z_j=(c/2)(e^u\omega^j+e^{-u}\omega^{-j})$. Each power $z_j^k$ with $0\le k<n$ is a linear combination of $\omega^{j\ell}$ for $|\ell|\le k$. Its alternating sum vanishes: $(-1)^j=\omega^{nj}$ and the geometric sum over $2n$ indices is zero unless $\ell+n$ is divisible by $2n$. Thus the certificate has the same value on $p$ and $Q_n$, since their difference has degree less than $n$. In particular $\max_K|p|\ge M_n$. For uniqueness suppose $\max_K|p|\le M_n$. Each $(-1)^jp(z_j)$ is in the closed complex disk of radius $M_n$, and their average is the positive real number $M_n$. Their real parts must therefore all equal $M_n$; the modulus bound then forces every imaginary part to vanish. Hence $p(z_j)=Q_n(z_j)$ for all $j$. The $2n$ boundary points are distinct because both semiaxes are positive and the angles are distinct modulo $2\pi$. A polynomial of degree less than $n$ vanishing there is zero. Every other complex monic polynomial therefore has strictly larger norm.

## Related topics

- [The minimal maximum modulus of a monic polynomial on [-1, 1]](is-least-chebyshev-monic.md): gives the least norm for real monic polynomials on the real interval, not for complex polynomials on a nondegenerate filled ellipse.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=234), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.4, (6.3.10), printed p. 224, for the real parametrization of the confocal ellipses, and Remark 6.3.3(b), printed p. 226, for its complex form. The monic minimax assertion, its uniqueness for complex coefficients, and the alternating-sample certificate are deductions here, not statements from those passages.
