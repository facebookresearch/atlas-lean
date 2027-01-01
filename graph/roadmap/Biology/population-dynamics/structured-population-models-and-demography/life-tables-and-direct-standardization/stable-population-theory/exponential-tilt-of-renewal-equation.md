# Exponential tilting of a half-line renewal equation

Let $\varphi:[0,\infty)\to[0,\infty)$ be measurable with finite, positive integral, and let $r\in\mathbb{R}$ satisfy $\int_0^\infty e^{-ra}\varphi(a)\,da=1$. Let $B,G:[0,\infty)\to\mathbb{R}$ be measurable and bounded on each finite interval $[0,T]$. Suppose that for every $t\ge 0$,

$$B(t)=G(t)+\int_0^t B(t-a)\varphi(a)\,da.$$

Set $B_r(t)=e^{-rt}B(t)$, $G_r(t)=e^{-rt}G(t)$, and $f(a)=e^{-ra}\varphi(a)$. Then $f$ is a probability density on $[0,\infty)$ and, for every $t\ge 0$,

$$B_r(t)=G_r(t)+\int_0^t B_r(t-a)f(a)\,da.$$

All integrals are with respect to Lebesgue measure.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Hyrien and N. M. Yanev, "Asymptotic behavior of cell populations described by two-type reducible age-dependent branching processes with non-homogeneous immigration", Math. Popul. Stud. 19(4) (2012), 164–176, doi:10.1080/08898480.2012.718934, Section 4, proof of Theorem 4.1, reduction from equation (8) to equation (10), specialized to a kernel with a density.
