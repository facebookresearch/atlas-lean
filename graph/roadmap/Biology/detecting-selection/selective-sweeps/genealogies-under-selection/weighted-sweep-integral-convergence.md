# Convergence of weighted sweep integrals

**Lemma (Durrett and Schweinsberg, equation (6.6)).** Let $L>0$ and $D=[-L,L]\times[0,1]$. Let $(\mu_N)_{N\ge 1}$ and $\mu$ be finite Borel measures on $D$, indexed by positive integers $N$ in the sequence, with $N\mu_N$ converging weakly to $\mu$ as $N\to\infty$. For each $N\ge 1$, let $r_N:[-L,L]\to[0,1]$, and let $r:[-L,L]\to[0,\infty)$ be bounded and continuous. Assume that every $r_N$ and $r$ vanishes at $0$, is nonincreasing on $[-L,0]$, and is nondecreasing on $[0,L]$. Suppose $(\log(2N))r_N\to r$ uniformly on $[-L,L]$ as $N\to\infty$. Then for every bounded uniformly continuous function $h:(0,1]\to\mathbb{R}$,

$$
\lim_{N\to\infty}\int_D s\,h\!\left(\exp\!\left(-\frac{r_N(x)\log(2N)}{s}\right)\right)(N\mu_N)(d(x,s))
=\int_D s\,h\!\left(\exp\!\left(-\frac{r(x)}{s}\right)\right)\mu(d(x,s)).
$$

Both weighted integrands are taken to be zero at $s=0$.

## Sources

- R. Durrett and J. Schweinsberg, A coalescent model for the effect of advantageous mutations on the genealogy of a population, Stochastic Process. Appl. 115 (2005), 1628–1657, Section 6, proof of Theorem 2.2, equation (6.6) (p. 25 of the arXiv version). <https://arxiv.org/abs/math/0411071>
