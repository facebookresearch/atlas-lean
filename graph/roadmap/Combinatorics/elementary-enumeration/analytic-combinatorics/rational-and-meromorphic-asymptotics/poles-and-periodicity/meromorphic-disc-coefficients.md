# Meromorphic coefficient expansion on a disc

Let $R>0$, and let $F\colon\mathbb C\to\mathbb C$ be [meromorphic in normal form](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-nf-on.md) on an open set $U$ containing the closed disc $|z|\le R$: near each point of $U$, $F$ either is holomorphic or has a genuine pole, at which it takes the value $0$. Suppose $F$ is holomorphic at $0$ and at every point of the circle $|z|=R$. Let $A$ be the set of points $\alpha$ with $|\alpha|<R$ at which the [order](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-order-at.md) $\operatorname{ord}_\alpha F$ is negative, the poles of $F$ inside the circle, and put $m_\alpha=-\operatorname{ord}_\alpha F\ge 1$. Then $A$ is finite and $0\notin A$. For each $\alpha\in A$ there is a polynomial $P_\alpha\in\mathbb C[X]$ of degree $m_\alpha-1$ such that, for every $n\ge 0$,

$$\alpha^{-n}P_\alpha(n)=-\operatorname{Res}_{z=\alpha}\!\left(F(z)z^{-n-1}\right).$$

For every $n\ge 0$, with $[z^n]F(z)$ the $n$-th Taylor coefficient of $F$ at $0$,

$$[z^n]F(z)=\sum_{\alpha\in A}\alpha^{-n}P_\alpha(n)+E_n,\qquad E_n=\frac{1}{2\pi i}\oint_{|z|=R}F(z)z^{-n-1}\,dz,$$

the circle run once counterclockwise, and the remainder satisfies

$$|E_n|\le R^{-n}\max_{|z|=R}|F(z)|.$$

The sum includes every pole inside the circle and is empty if there are none. Normal form fixes $F$ to $0$ at each pole, and no clause of the conclusion uses those values.

## Proof

The proof is the contour argument of the sources. The poles in the open disc lie in the support of the divisor of $F$ on that disc, which is [finite](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/divisor-ball-support-finite.md). At a point of nonnegative order the normal form makes $F$ holomorphic, so the kernel $F(z)z^{-n-1}$ is holomorphic on the closed disc away from the finite set $A\cup\{0\}$. Near $\alpha\in A$, $F(z)=(z-\alpha)^{-m_\alpha}H_\alpha(z)$ off $\alpha$ with $H_\alpha$ holomorphic at $\alpha$ and $H_\alpha(\alpha)\ne 0$ ([integer order as a local factorisation](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-order-at-eq-int-iff.md)), and the [residue polynomial](pole-residue-polynomial.md) of that pole, with its sign changed, is $P_\alpha$. The [residue theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem-closed-ball.md), applied to the kernel with the singular set $A\cup\{0\}$, writes the integral over $|z|=R$ as the sum of the integrals over small circles about these points, each $2\pi i$ times the [residue](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue-eq-circle-integral.md) there. At $0$ that residue is $[z^n]F(z)$, by [Cauchy's formula](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md) on a small disc about $0$. Finally $E_n$ is the $n$-th coefficient of the Cauchy power series of $F$ on $|z|=R$ at $(1,\dots,1)$, and [Cauchy's estimate](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md) bounds it by $R^{-n}$ times the mean of $|F|$ on the circle, which is at most its maximum there. If $A$ is empty, $F$ is holomorphic on the closed disc, and Cauchy's formula there gives the coefficient as $E_n$ directly.

## Depends on

- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue.md)
- [Meromorphic functions in normal form](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-nf-on.md)
- [Order of a meromorphic function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-order-at.md)

## Proof depends on

- [Residue polynomial for a pole under coefficient extraction](pole-residue-polynomial.md)
- [Residue theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem-closed-ball.md)
- [The residue as a circle integral](../../../../../Analysis/complex-analysis/cauchy-theory/residue-theorem/residue-eq-circle-integral.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Integer order of a meromorphic function as a local factorisation](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/meromorphic-order-at-eq-int-iff.md)
- [A meromorphic function has finitely many zeros and poles in an open disc](../../../../../Analysis/complex-analysis/cauchy-theory/local-normal-form-of-holomorphic-functions/divisor-ball-support-finite.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.2, Theorem IV.10, equation (29), contour proof and Note IV.27, pp. 258–259](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Definition 3.5 and equation (3.6), p. 80; Proposition 3.7 and its proof, pp. 81–82](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
