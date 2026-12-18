# Quadratic Gaussian integral on an oriented segment

Let $\zeta\in\mathbb C$, $\phi\in\mathbb R$, $q,u,v>0$ be real, and $\epsilon\in\{-1,1\}$. Orient the segment $\gamma(x)=\zeta+\epsilon i e^{-i\phi/2}x$ by increasing $x$ from $-u$ to $v$. For a continuous integrand $H$ on the segment, write $\int_\gamma H(z)\,dz=\int_{-u}^{v}H(\gamma(x))\gamma'(x)\,dx$. Then

$$\int_\gamma \exp\!\left(\tfrac12 q e^{i\phi}(z-\zeta)^2\right)\,dz=\epsilon i e^{-i\phi/2}\int_{-u}^{v}e^{-q x^2/2}\,dx.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, Analytic Combinatorics, 1st ed., Cambridge University Press (2009), https://ac.cs.princeton.edu/home/AC.pdf, §IV.2.2, printed p. 234, and §VIII.3, Eq. (18) and its change-of-variable discussion, printed p. 553.
