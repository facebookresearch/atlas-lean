# Intermitotic-time histogram converges uniformly

This page is about the histogram of intermitotic times (ages at division) of a labeled cohort of an age-structured cell population tracked until a time $T$. It asks when this histogram approaches its long-time limit uniformly in age, and not only in the mean.

**Setting.** Cells of age $a$ divide at rate $\beta(a)\ge0$ and die at rate $\mu\ge0$. In exponents, $\int_0^a\beta$ stands for $\int_0^a\beta(a')\,da'$. Cells present during a labeling window of length $t_0$ are tracked until time $T$. With $\lambda$ the Malthus parameter and $\rho>0$ a scaling constant, their age density is $\bar p(t,a)=\rho\,e^{-\int_0^a(\beta+\mu+\lambda)}e^{\lambda t}$ for $t\le a\le t+t_0$ and $\bar p(t,a)=0$ otherwise. The histogram of their **intermitotic times** is

$$
I_T(a)=C_T^{-1}\int_0^T\beta(a)\,\bar p(t,a)\,dt ,\qquad C_T=\int_0^\infty\int_0^T\beta(a)\,\bar p(t,a)\,dt\,da ,
$$

and its limit is $I_\infty(a)=\beta(a)e^{-\int_0^a(\beta+\mu)}\big/\int_0^\infty\beta(s)e^{-\int_0^s(\beta+\mu)}\,ds$.

**Theorem.** Assume the hypotheses of [Intermitotic-time histogram converges in L1](intermitotic-time-histogram-converges-in-l1.md): $\int_0^\infty\beta=\infty$, $\beta(a)=0$ for $a\le t_0$, and the initial age distribution vanishes beyond $t_0$. If in addition $\beta(a)e^{-\int_0^a\beta}\to0$ (e.g. $\beta$ bounded or monotone), the convergence is uniform in $a$. Here the limit of $\beta(a)e^{-\int_0^a\beta}$ is taken as $a\to\infty$, and uniform convergence means $\sup_{a\ge0}|I_T(a)-I_\infty(a)|\to0$ as $T\to\infty$.

## Depends on

- [Intermitotic-time histogram converges in L1](intermitotic-time-histogram-converges-in-l1.md)

## Proof depends on

- [Intermitotic-time histogram converges in L1](intermitotic-time-histogram-converges-in-l1.md)

## Sources

- P. Gabriel, S. P. Garbett, V. Quaranta, D. R. Tyson and G. F. Webb, "The contribution of age structure to cell population responses to targeted therapeutics", arXiv:1112.1590 (2011), Remark 2 after Claim 1 (Section 3), <https://doi.org/10.48550/arXiv.1112.1590>.
