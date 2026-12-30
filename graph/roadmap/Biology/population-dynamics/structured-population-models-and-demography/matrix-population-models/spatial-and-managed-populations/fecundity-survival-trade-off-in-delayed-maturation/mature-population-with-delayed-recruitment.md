# Mature population with delayed recruitment

Let $\alpha,\beta,a,b,K>0$ be real numbers with $a>be^{-K}$, and let $\overline p\in(0,1)$. For a maturation delay $\tau\in\mathbb N_0$, the mature population size $N_t$ is defined for $t\ge-\tau$ by its initial values $N_{-\tau},\dots,N_0$ and the recurrence

$$N_{t+1}=\frac{N_t}{1+\alpha+\beta N_t}+m(\tau)\,N_{t-\tau}\quad(t\ge0),\qquad m(\tau)=\big(a-be^{-K(\tau+1)}\big)\,\overline p^{\,\tau+1}.$$

The first term is Beverton–Holt survival of the adults. The second counts the offspring born $\tau$ breeding cycles earlier that survive to maturity: the fecundity $a-be^{-K(\tau+1)}$ increases with $\tau$, and the immature survive each cycle with probability $\overline p$.

In the model the initial values are nonnegative. For other real initial values the recurrence is read with a quotient of denominator $0$ counted as $0$.

## Sources

- C. J. Greyson-Gaito, S. H. Streipert, G. S. K. Wolkowicz, "Adding a fecundity-survival trade-off to a discrete population model with maturation delay", *Mathematical Biosciences* 400 (2026), 109767, Section 3 (model (EqT1BH)), Theorems 8, 9, 11, 12, 13, 21 and 22, <https://doi.org/10.1016/j.mbs.2026.109767> (preprint arXiv:2507.18765).
