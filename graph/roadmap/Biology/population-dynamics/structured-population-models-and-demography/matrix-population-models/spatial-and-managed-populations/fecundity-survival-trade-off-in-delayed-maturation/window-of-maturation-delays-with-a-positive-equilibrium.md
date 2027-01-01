# Window of maturation delays with a positive equilibrium

Let $\alpha,\beta,a,b,K>0$ be real numbers with $a>be^{-K}$, let $\overline p\in(0,1)$ and let $P=\ln(1/\overline p)$. In the model of a [mature population with delayed recruitment](mature-population-with-delayed-recruitment.md) with maturation delay $\tau\in\mathbb N_0$, the recruitment factor is

$$m(\tau)=\big(a-be^{-K(\tau+1)}\big)\,\overline p^{\,\tau+1},$$

and a *positive equilibrium* is a number $N>0$ with $N=\frac{N}{1+\alpha+\beta N}+m(\tau)N$.

For real $t$ put $m(t)=\big(a-be^{-K(t+1)}\big)e^{-P(t+1)}$, which agrees with $m(\tau)$ at $t=\tau\in\mathbb N_0$. If

$$\Big(\frac{aP}{b(P+K)}\Big)^{P/K}\frac{aK}{P+K}>\frac{\alpha}{1+\alpha},$$

then there are real numbers $\tau_1<\tau_2$ with $m(\tau_1)=m(\tau_2)=\frac{\alpha}{1+\alpha}$ such that:

- for real $t$, $m(t)>\frac{\alpha}{1+\alpha}$ exactly when $\tau_1<t<\tau_2$;
- for every delay $\tau\in\mathbb N_0$ with $m(\tau)<1$, a positive equilibrium exists exactly when $\tau_1<\tau<\tau_2$.

The window $(\tau_1,\tau_2)$ is an interval of real numbers; it may contain no $\tau\in\mathbb N_0$.

## Sources

- C. J. Greyson-Gaito, S. H. Streipert, G. S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete population model with maturation delay", *Mathematical Biosciences* 400 (2026), 109767, Section 3 (model (EqT1BH)), Theorems 8, 9, 11, 12, 13, 21 and 22, <https://doi.org/10.1016/j.mbs.2026.109767> (preprint arXiv:2507.18765).
