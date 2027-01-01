# Global stability of the positive equilibrium under delayed recruitment

Let $\alpha,\beta,a,b,K>0$ be real numbers with $a>be^{-K}$, and let $\overline p\in(0,1)$. For a maturation delay $\tau\in\mathbb N_0$, let $N_t$ be the [mature population with delayed recruitment](mature-population-with-delayed-recruitment.md)

$$N_{t+1}=\frac{N_t}{1+\alpha+\beta N_t}+m(\tau)\,N_{t-\tau},\qquad m(\tau)=\big(a-be^{-K(\tau+1)}\big)\,\overline p^{\,\tau+1},$$

with initial values $N_{-\tau},\dots,N_0\ge0$.

Suppose that $m(\tau)<1$ and $(1+\alpha)\,m(\tau)>\alpha$. Then

$$N_+^*=\frac{(1+\alpha)m(\tau)-\alpha}{\beta\,(1-m(\tau))}$$

is positive and is the unique positive equilibrium, that is, the only $N>0$ with $N=\frac{N}{1+\alpha+\beta N}+m(\tau)N$. Moreover:

- $N_+^*$ is stable: for every $\varepsilon>0$ there is $\delta>0$ such that, if $N_{-i}\ge0$ and $|N_{-i}-N_+^*|<\delta$ for $0\le i\le\tau$, then $|N_t-N_+^*|<\varepsilon$ for all $t\ge-\tau$;
- $N_t\to N_+^*$ as $t\to\infty$ for all initial values $N_{-\tau},\dots,N_0\ge0$ that are not all zero;
- the extinction equilibrium $0$ is unstable, that is, not stable in the same sense.

## Sources

- C. J. Greyson-Gaito, S. H. Streipert, G. S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete population model with maturation delay", *Mathematical Biosciences* 400 (2026), 109767, Section 3 (model (EqT1BH)), Theorems 8, 9, 11, 12, 13, 21 and 22, <https://doi.org/10.1016/j.mbs.2026.109767> (preprint arXiv:2507.18765).
