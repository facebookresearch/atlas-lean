# Stochastic Fubini theorem

Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{t\ge 0},P)$ be a filtered probability space satisfying the usual conditions, let $W$ be a $d$-dimensional $(\mathcal{F}_t)$-Brownian motion and fix $\tau>0$. Let $\phi\colon[0,\tau]\times[0,\tau]\times\Omega\to\mathbb{R}^d$, $(t,u,\omega)\mapsto\phi(t,u,\omega)$, be measurable with respect to the product of the progressive $\sigma$-algebra in $(t,\omega)$ and the Borel $\sigma$-algebra in $u$, and assume

$$
\int_0^\tau\Bigl(\int_0^\tau|\phi(t,u)|^2\,dt\Bigr)^{1/2}du<\infty\qquad\text{almost surely}.
$$

**Theorem.** For almost every $u$ the stochastic integral $I(u)=\int_0^\tau\phi(t,u)\cdot dW_t$ is defined, and $I$ has a version that is jointly measurable in $(u,\omega)$ and almost surely integrable in $u$. The process $t\mapsto\int_0^\tau\phi(t,u)\,du$ is progressively measurable with $\int_0^\tau\bigl|\int_0^\tau\phi(t,u)\,du\bigr|^2dt<\infty$ almost surely, and

$$
\int_0^\tau\Bigl(\int_0^\tau\phi(t,u)\cdot dW_t\Bigr)du=\int_0^\tau\Bigl(\int_0^\tau\phi(t,u)\,du\Bigr)\cdot dW_t\qquad\text{almost surely}.
$$

## Depends on

- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô processes and their quadratic variation](../../../../Probability/stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md)

## Proof route

The integrability of $t\mapsto\int_0^\tau\phi(t,u)\,du$ follows from Minkowski's integral inequality, and the finiteness of $\int_0^\tau|\phi(t,u)|^2\,dt$ for almost every $u$ from the ordinary Fubini theorem. For integrands that are finite sums of products of an elementary progressive process in $(t,\omega)$ and a bounded Borel function of $u$, the identity is linearity of both integrals. The general case follows by approximating $\phi$ by such integrands in the norm $E\bigl[\int_0^\tau(\int_0^\tau|\phi|^2dt)^{1/2}du\wedge 1\bigr]$ after localization, using the Burkholder–Davis–Gundy inequality to control the stochastic integrals uniformly in $u$.

## Sources

- Mark C. Veraar, "The stochastic Fubini theorem revisited", *Stochastics* 84(4), 2012, [doi:10.1080/17442508.2011.618883](https://doi.org/10.1080/17442508.2011.618883).
