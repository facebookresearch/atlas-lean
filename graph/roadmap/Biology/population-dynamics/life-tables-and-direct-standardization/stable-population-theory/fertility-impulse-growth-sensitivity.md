# Growth-rate sensitivity to a fertility impulse

Let $\mu$ be a nonnegative locally integrable mortality rate on $[0,\infty)$, let $l(a)=\exp(-\int_0^a\mu(u)\,du)$ be survivorship, and let $m$ be a nonnegative measurable maternity rate. Let $r\in\mathbb R$ satisfy $\int_0^\infty e^{-ra}l(a)m(a)\,da=1$. Assume $\int_0^\infty (1+a)e^{-(r-\varepsilon)a}l(a)m(a)\,da<\infty$ for some $\varepsilon>0$, and set $\bar A=\int_0^\infty a e^{-ra}l(a)m(a)\,da>0$. Fix $x\ge 0$, keep survivorship fixed, and add a fertility point mass of size $\theta$ at age $x$, counting its full mass also at $x=0$. For real $\theta$ near zero, the perturbed Euler–Lotka equation in the real variable $s$ is

$$\int_0^\infty e^{-sa}l(a)m(a)\,da+\theta e^{-sx}l(x)=1.$$

This equation determines a locally unique continuously differentiable branch $s=r(\theta)$ with $r(0)=r$. Its derivative is

$$r'(0)=\frac{e^{-rx}l(x)}{\bar A}.$$

If $B=\int_0^\infty e^{-ra}l(a)\,da$ is finite, the birth rate $b=1/B$ and stable age density $c(x)=b e^{-rx}l(x)$ give the equivalent expression $c(x)/(b\bar A)$.

## Depends on

None.

## Proof depends on

- [Implicit differentiation of the Euler–Lotka root](euler-lotka-implicit-derivative.md)

## Sources

- H. Caswell, Sensitivity Analysis: Matrix Methods in Demography and Ecology, Springer (2019), doi:10.1007/978-3-030-10534-1, Secs. 3.2 and 3.2.2, eqs. (3.1)–(3.3), (3.5)–(3.6), (3.8), and (3.24)–(3.25), pp. 32 and 35.
