# Pollaczek-Khinchine formula for the ruin probability

In the classical risk model the maximal aggregate loss is a geometric sum of independent ladder heights, so the survival probability is an explicit compound geometric distribution built from the integrated tail of the claims.

**Setting.** In the classical risk model the surplus is $U_t=u+ct-\sum_{i=1}^{N_t}X_i$ with initial capital $u\ge 0$, a Poisson process $N$ of rate $\lambda>0$, and i.i.d. claims $X_i>0$ independent of $N$ with distribution function $F$ and mean $\mu\in(0,\infty)$. The premium rate is $c=(1+\theta)\lambda\mu$ with safety loading $\theta>0$. The ruin probability is $\psi(u)=P(\inf_{t\ge 0}U_t<0)$, and $F_I$ is the integrated-tail distribution of $F$.

**Theorem (Pollaczek–Khinchine; Beekman convolution formula).** For every $u\ge 0$,

$$
1-\psi(u)=\sum_{n=0}^\infty\frac{\theta}{1+\theta}\Big(\frac{1}{1+\theta}\Big)^n F_I^{*n}(u),
$$

where $F_I^{*0}$ is the unit mass at $0$. Equivalently, the maximal aggregate loss $\sup_{t\ge 0}(u-U_t)$ has the law of $\sum_{i=1}^N Y_i$ with $N$ geometric, $P(N=n)=\frac{\theta}{1+\theta}(1+\theta)^{-n}$ for $n\ge 0$, independent of i.i.d. $Y_i\sim F_I$. In particular $\psi(0)=1/(1+\theta)$.

## Expansion

- Show that the surplus ever falls below its initial level with probability $\lambda\mu/c=1/(1+\theta)$, by a martingale or renewal argument.
- Show that the undershoot at the first descending ladder epoch has density $\overline{F}(y)/\mu$.
- Use the strong Markov property to make successive ladder heights i.i.d., so the number of ladder epochs is geometric and the maximal loss is a compound geometric sum.

## Depends on

- [Ladder-height (integrated-tail) distribution](ladder-height-distribution.md)

## Proof depends on

None.

## Sources

- [S. Asmussen, H. Albrecher, Ruin Probabilities, 2nd ed., World Scientific (2010)](https://doi.org/10.1142/7431)
- N. L. Bowers, H. U. Gerber, J. C. Hickman, D. A. Jones, C. J. Nesbitt, Actuarial Mathematics, 2nd ed., Society of Actuaries (1997)
