# Optimal boundary mass split for an annular Steklov level

On the round annulus $1<r<e^L$ with $L>0$, assign boundary measures $p\,d\theta$ on the inner circle and $(1-p)\,d\theta$ on the outer circle, $0<p<1$. These are **masses per unit angle**: the total boundary mass is $2\pi$, independent of the radii. For a real smooth function $u$ on the closed annulus with traces $v_0,v_L$, set

$$
 \mathcal E(u)=\int |\nabla u|^2\,dA,\qquad \mathcal B_p(u)=\int_0^{2\pi}\big(p v_0^2+(1-p)v_L^2\big)\,d\theta.
$$

The first positive weighted Steklov level $\sigma_1(L,p)$ is the infimum of $\mathcal E(u)/\mathcal B_p(u)$ over nonzero boundary traces with $\int_0^{2\pi}(p v_0+(1-p)v_L)\,d\theta=0$. Set $k=p(1-p)$ and $C=\coth L$. This infimum is attained, and

$$
 \sigma_1(L,p)=\min\!\left\{\frac{1}{Lk},\ \frac{2}{C+\sqrt{C^2-4k}}\right\}.
$$

The first entry is radial and the second is the first angular level. The minimizing space is radial (dimension one) or first angular (dimension two over $\mathbb R$) according to which entry is strictly smaller, and their direct sum in case of equality.

Let $t_*>0$ be the unique solution of $t_*\tanh t_*=1$, and set $L_*=2t_*$. At each fixed modulus the maximizing mass splits and values are exactly

$$
 \begin{array}{c|c|c}
  &\text{maximizing splits}&\max_p\sigma_1(L,p)\\ \hline
 0<L\le L_* &p=1/2&2\tanh(L/2)\\
 L>L_* &p(1-p)=(L\coth L-1)/L^2&1/(\coth L-1/L).
 \end{array}
$$

For $L>L_*$ the equation gives two distinct maximizing splits, exchanged by swapping the boundary masses. Over all $L>0$ and $0<p<1$, the unique maximum is $2/t_*$, attained at $L=L_*,p=1/2$. Only densities constant on each component are varied here, not arbitrary boundary weights or metrics.

## Depends on

- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)

## Proof depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Complex hyperbolic sine](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.5), printed pp. 226–227, for the polar equation and radial/angular separation; the annulus observation on printed p. 228 and Remark 6.B.1(a), printed p. 245, for retaining both radial powers and the logarithmic solution. The main result is derived here.
