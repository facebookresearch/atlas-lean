# Intermitotic-time histogram converges in L1

This page is about the intermitotic times (ages at division) recorded when a labeled cohort of an exponentially growing, age-structured cell population is tracked until a time $T$. It asks whether the histogram of these times has a simple limit when the observation time $T$ grows.

**Model.** Proliferating cells of age $a$ (time since birth) have density $p(t,a)$, divide at age-dependent rate $\beta(a)\ge0$ and die at rate $\mu\ge0$. Here no daughter becomes quiescent:

$$
\partial_tp+\partial_ap+\bigl(\beta(a)+\mu\bigr)p=0,\qquad p(t,0)=2\int_0^\infty\beta(a)p(t,a)\,da .
$$

In exponents, $\int_0^a\beta$ stands for $\int_0^a\beta(a')\,da'$, and likewise for the other integrands; $\int_0^\infty\beta$ stands for $\lim_{a\to\infty}\int_0^a\beta(a')\,da'$. The probability that a cell has not divided by age $a$ is $e^{-\int_0^a\beta}$, so one assumes $\int_0^\infty\beta=\infty$ (every cell eventually divides). At exponential equilibrium with Malthus parameter $\lambda$, the unique $\lambda>0$ with $1=2\int_0^\infty\beta(a)e^{-\int_0^a(\beta+\mu+\lambda)}\,da$, the age profile is $\hat p(a)\propto e^{-\int_0^a(\beta+\mu+\lambda)}$.

In a live-cell experiment, cells present during a labeling window of length $t_0>0$ (ages truncated to $[0,t_0]$) are tracked until time $T$; their daughters are not tracked. Their age density at time $t\ge0$ is the transported truncated equilibrium profile

$$
\bar p(t,a)=\rho\,e^{-\int_0^a(\beta+\mu+\lambda)}e^{\lambda t}\ \text{ for } t\le a\le t+t_0,\qquad \bar p(t,a)=0\ \text{ otherwise},
$$

with $\rho>0$ a scaling constant. The initial age distribution of the tracked cells is $\bar p(0,a)$. The histogram of their **intermitotic times** (ages at division) is

$$
I_T(a)=C_T^{-1}\int_0^T\beta(a)\,\bar p(t,a)\,dt ,\qquad C_T=\int_0^\infty\int_0^T\beta(a)\,\bar p(t,a)\,dt\,da ,
$$

where the normalization $C_T$ makes $\int_0^\infty I_T(a)\,da=1$.

**Theorem.** Assume $\int_0^\infty\beta=\infty$ and $\beta(a)=0$ for $a\le t_0$ (no cell divides faster than $t_0$), and the initial age distribution vanishes beyond $t_0$. Then
$$
\int_0^\infty\bigl|I_T(a)-I_\infty(a)\bigr|\,da\longrightarrow0\quad(T\to\infty),\qquad I_\infty(a)=\frac{\beta(a)e^{-\int_0^a(\beta+\mu)}}{\int_0^\infty\beta(s)e^{-\int_0^s(\beta+\mu)}\,ds}.
$$

## Expansion

Along characteristics $\bar p(t,a)=\rho e^{-\int_0^a(\beta+\mu+\lambda)}e^{\lambda t}$ on $t\le a\le t+t_0$, so integrating $\beta\bar p$ over $t\in[0,T]$ gives, for each age $a$, a factor $\int_{\max(0,a-t_0)}^{\min(a,T)}e^{\lambda t}dt$ times $\beta(a)e^{-\int_0^a(\beta+\mu+\lambda)}$. Because $\beta=0$ on $[0,t_0]$, only ages $a>t_0$ contribute, where for $T\ge a$ the factor equals $e^{\lambda a}(1-e^{-\lambda t_0})/\lambda$, exactly cancelling the $e^{-\lambda a}$ in the profile; hence $I_T\to I_\infty$, with the tail $a>T$ vanishing in $L^1$ because $\int_0^\infty\beta e^{-\int\beta}=1$.

## Depends on

- [Reproductive number from growth rate and generation interval](../../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/reproduction-number.md)

## Proof depends on

None.

## Sources

- P. Gabriel, S. P. Garbett, V. Quaranta, D. R. Tyson and G. F. Webb, "The contribution of age structure to cell population responses to targeted therapeutics", arXiv:1112.1590 (2011), Claim 1 (Section 3) and Theorem 1 (Appendix B, convergence of the IMT distribution), <https://doi.org/10.48550/arXiv.1112.1590>.
