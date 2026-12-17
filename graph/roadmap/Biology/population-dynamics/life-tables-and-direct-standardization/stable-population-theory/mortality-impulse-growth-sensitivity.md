# Growth-rate sensitivity to a mortality impulse

Let $\mu$ be a nonnegative locally integrable mortality rate on $[0,\infty)$, let $l(a)=\exp(-\int_0^a\mu(u)\,du)$ be survivorship, and let $m$ be a nonnegative measurable maternity rate. Let $r\in\mathbb R$ satisfy $\int_0^\infty e^{-ra}l(a)m(a)\,da=1$. Assume $\int_0^\infty (1+a)e^{-(r-\varepsilon)a}l(a)m(a)\,da<\infty$ for some $\varepsilon>0$, and set $\bar A=\int_0^\infty a e^{-ra}l(a)m(a)\,da>0$. For $x\ge 0$, add a mortality impulse of mass $\theta$ at age $x$ by multiplying survivorship by $e^{-\theta}$ at ages $a>x$ and leaving it unchanged at $a\le x$. With maternity fixed, the perturbed Euler–Lotka equation determines a locally unique continuously differentiable branch $r(\theta)$ for real $\theta$ near zero, with $r(0)=r$. Its derivative is

$$r'(0)=-\frac{1}{\bar A}\int_x^\infty e^{-ra}l(a)m(a)\,da.$$

If $B=\int_0^\infty e^{-ra}l(a)\,da$ is finite, define the birth rate $b=1/B$, the stable age density $c(x)=b e^{-rx}l(x)$, and the reproductive value $v(x)=\frac{e^{rx}}{l(x)}\int_x^\infty e^{-ra}l(a)m(a)\,da$. The same derivative is $-c(x)v(x)/(b\bar A)$.

## Depends on

None.

## Proof depends on

- [Implicit differentiation of the Euler–Lotka root](euler-lotka-implicit-derivative.md)

## Sources

- H. Caswell, Sensitivity Analysis: Matrix Methods in Demography and Ecology, Springer (2019), doi:10.1007/978-3-030-10534-1, Secs. 3.2–3.2.1, eqs. (3.1)–(3.7) and (3.16)–(3.23), pp. 32–35.
