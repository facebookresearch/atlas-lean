# Invariant density with immigration

With immigration and constant parameters, the two-species Wright–Fisher diffusion with selection keeps both species present in the long run. This page identifies the stationary law of the proportion of one species, and the stationary expected Simpson index that follows from it.

Consider the two-species Wright–Fisher diffusion with constant selection $s$, immigration rate $m>0$ and metacommunity proportion $p\in(0,1)$,

$$ dX_t=\big[m(p-X_t)+sX_t(1-X_t)\big]dt+\sqrt{2X_t(1-X_t)}\,dB_t,\qquad X_t\in[0,1], $$

where $B$ is a standard Brownian motion, with generator $\mathscr Lf=x(1-x)f''+[m(p-x)+sx(1-x)]f'$. The Simpson index of the two-species community is $\mathscr S=X^2+(1-X)^2$, the large-population probability that two individuals chosen at random belong to the same species. $E_\pi$ denotes expectation when $X$ has law $\pi$.

**Theorem.** Let $m>0$. The process has the unique invariant probability density

$$ \pi(x)=c\,x^{mp-1}(1-x)^{m(1-p)-1}e^{sx},\qquad 0<x<1, $$

where the constant $c$ is chosen so that $\int_0^1\pi(x)\,dx=1$. When $s=0$, $\pi$ is the $\mathrm{Beta}(mp,m(1-p))$ law. For the stationary Simpson index this gives $E_\pi[\mathscr S]=1-2E_\pi[X]+2E_\pi[X^2]$, computable from moments of the Beta-type density $\pi$.

## Expansion

The density solves the stationary Fokker–Planck equation, $\pi\propto\frac{1}{x(1-x)}\exp\int\frac{m(p-x)+sx(1-x)}{x(1-x)}\,dx$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Subsection "The case with immigration ($m\neq0$): invariant measure", equation (mesinv2). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
