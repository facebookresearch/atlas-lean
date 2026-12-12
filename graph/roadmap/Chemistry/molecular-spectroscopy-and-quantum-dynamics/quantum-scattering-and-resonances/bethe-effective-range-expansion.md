# Bethe Effective-Range Expansion Theorem

For an exponentially decaying potential with finite nonzero scattering length, $k\cot\delta_0(k)$ is an analytic function of $k^2$ near zero whose first two Taylor coefficients are $-1/a$ and half the effective range, given by Bethe's integral of zero-energy wavefunctions.

Work in units with $\hbar^2/(2m)=1$. Let $V:(0,\infty)\to\mathbb{R}$ satisfy $\int_0^1r|V(r)|\,dr<\infty$ and $|V(r)|\le Ce^{-\mu r}$ for $r\ge1$, with constants $C,\mu>0$. For $k>0$ let $\delta_0(k)$ be the s-wave phase shift of $-u''+Vu=k^2u$, $u(0)=0$, defined modulo $\pi$ by $u\propto\sin(kr+\delta_0)+o(1)$. Assume the scattering length

$$
a=-\lim_{k\to0^+}\frac{\tan\delta_0(k)}{k}
$$

exists and is finite and nonzero. Let $u_0$ be the zero-energy solution, $-u_0''+Vu_0=0$ with $u_0(0)=0$, normalized so that $u_0(r)-(1-r/a)\to0$ as $r\to\infty$, and set $\psi_0(r)=1-r/a$ for all $r\ge0$. Then:

1. There are $\rho>0$ and a function $F$ analytic on $\{z\in\mathbb{C}:|z|<\rho\}$ with $k\cot\delta_0(k)=F(k^2)$ for $0<k<\sqrt{\rho}$.

2. $F(0)=-1/a$ and $F'(0)=r_e/2$, where the integral below converges absolutely and

    $$
    r_e=2\int_0^\infty\left(\psi_0(r)^2-u_0(r)^2\right)dr .
    $$

    Hence $k\cot\delta_0(k)=-\frac1a+\frac12r_ek^2+O(k^4)$ as $k\to0^+$.

3. For $l\ge1$, if the limit of $\tan\delta_l(k)/k^{2l+1}$ as $k\to0^+$ is finite and nonzero, then $k^{2l+1}\cot\delta_l(k)$ is likewise an analytic function of $k^2$ near $0$.

## Context

The effective-range expansion summarizes low-energy collisions by two numbers, the scattering length and effective range, and underlies cold-atom and cold-molecule collision physics and pseudopotential models.

## Depends on

None.

## Proof depends on

None.

## Expansion

Exponential decay makes the Jost function analytic in the strip $|\operatorname{Im}k|<\mu/2$; since $k\cot\delta_0$ is an even meromorphic function of $k$ there, it is a meromorphic function of $k^2$, and the nonzero finite scattering length excludes a pole or zero at the origin. For the integral formula, apply the Wronskian identity $[u_1u_2'-u_2u_1']_0^R=(k_1^2-k_2^2)\int_0^Ru_1u_2\,dr$ to the exact solutions and, separately, to their free asymptotic forms normalized as $\sin(kr+\delta)/\sin\delta$. Subtracting and letting $R\to\infty$ gives $k\cot\delta_0+1/a=\frac12k^2\int_0^\infty(\psi_0\psi_k-u_0u_k)\,dr$, and the limit $k\to0$ yields the formula. Prerequisites are analytic continuation of Jost solutions under exponential decay, uniform convergence of the integral near $k=0$, and the higher-partial-wave Riccati-Bessel analogue.

## Sources

- H. A. Bethe, Theory of the Effective Range in Nuclear Scattering, Phys. Rev. 76, 38-50 (1949): [doi:10.1103/PhysRev.76.38](https://doi.org/10.1103/PhysRev.76.38)
