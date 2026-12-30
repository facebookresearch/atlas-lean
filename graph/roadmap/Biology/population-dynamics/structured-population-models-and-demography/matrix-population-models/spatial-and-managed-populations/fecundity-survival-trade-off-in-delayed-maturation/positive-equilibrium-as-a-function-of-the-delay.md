# Positive equilibrium as a function of the maturation delay

Let $\alpha,\beta,a,b,K>0$ be real numbers with $a>be^{-K}$, let $\overline p\in(0,1)$ and let $P=\ln(1/\overline p)$. In the model of a [mature population with delayed recruitment](mature-population-with-delayed-recruitment.md) with maturation delay $\tau\in\mathbb N_0$, the recruitment factor is

$$m(\tau)=\big(a-be^{-K(\tau+1)}\big)\,\overline p^{\,\tau+1},$$

and a *positive equilibrium* is a number $N>0$ with $N=\frac{N}{1+\alpha+\beta N}+m(\tau)N$.

For a delay $\tau\in\mathbb N_0$ with $m(\tau)<1$ put

$$N_+^*(\tau)=\frac{(1+\alpha)m(\tau)-\alpha}{\beta\,(1-m(\tau))},$$

which is the positive equilibrium when $(1+\alpha)m(\tau)>\alpha$, and let

$$\widehat\tau=\frac1K\ln\frac{b(P+K)}{a\,e^{K}P}.$$

Then $N_+^*(\tau)$ increases for $\tau\le\widehat\tau$ and decreases for $\tau\ge\widehat\tau$. That is, for integers $0\le i<j$ with $m(i)<1$ and $m(j)<1$:

- if $j\le\widehat\tau$, then $N_+^*(i)<N_+^*(j)$;
- if $i\ge\widehat\tau$, then $N_+^*(j)<N_+^*(i)$.

In particular this holds for the delays at which the positive equilibrium exists.

## Sources

- C. J. Greyson-Gaito, S. H. Streipert, G. S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete population model with maturation delay", *Mathematical Biosciences* 400 (2026), 109767, Section 3 (model (EqT1BH)), Theorems 8, 9, 11, 12, 13, 21 and 22, <https://doi.org/10.1016/j.mbs.2026.109767> (preprint arXiv:2507.18765).
