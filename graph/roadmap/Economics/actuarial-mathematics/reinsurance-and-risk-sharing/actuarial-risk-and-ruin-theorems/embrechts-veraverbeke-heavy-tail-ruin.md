# Embrechts-Veraverbeke subexponential ruin asymptotic

For heavy-tailed claims whose integrated tail is subexponential, the ruin probability is asymptotically the integrated tail divided by the safety loading, and this asymptotic actually characterizes the subexponential case.

**Setting.** In the classical risk model the surplus is $U_t=u+ct-\sum_{i=1}^{N_t}X_i$ with initial capital $u\ge 0$, a Poisson process $N$ of rate $\lambda>0$, and i.i.d. claims $X_i>0$ independent of $N$ with distribution function $F$ and mean $\mu\in(0,\infty)$. The premium rate is $c=(1+\theta)\lambda\mu$ with safety loading $\theta>0$. The ruin probability is $\psi(u)=P(\inf_{t\ge 0}U_t<0)$, and $F_I$ is the integrated-tail distribution of $F$.

**Theorem (Embrechts and Veraverbeke 1982).** The following are equivalent:

1. $F_I$ is subexponential;
2. the survival function $1-\psi$ is subexponential as a distribution on $[0,\infty)$;
3. as $u\to\infty$,

    $$
    \psi(u)\sim\frac{1}{\theta}\,\overline{F_I}(u)=\frac{1}{\theta\mu}\int_u^\infty\overline{F}(y)\,dy.
    $$

## Expansion

- Represent $1-\psi$ as the compound geometric distribution of the Pollaczek–Khinchine formula.
- For subexponential $F_I$, use $\overline{F_I^{*n}}(u)\sim n\overline{F_I}(u)$ and Kesten's bound to justify summing the series termwise, giving the constant $\sum_n n\frac{\theta}{1+\theta}(1+\theta)^{-n}=1/\theta$.
- For the converse, use the closure of the subexponential class under compound geometric sums and the ratio asymptotics to recover subexponentiality of $F_I$.

## Depends on

- [Subexponential distribution](subexponential-distribution.md)
- [Ladder-height (integrated-tail) distribution](ladder-height-distribution.md)

## Proof depends on

- [Pollaczek-Khinchine formula for the ruin probability](pollaczek-khinchine-ruin-formula.md)

## Sources

- [P. Embrechts, N. Veraverbeke, Estimates for the probability of ruin with special emphasis on the possibility of large claims, Insurance: Mathematics and Economics 1 (1982) 55–72](https://doi.org/10.1016/0167-6687(82)90021-x)
