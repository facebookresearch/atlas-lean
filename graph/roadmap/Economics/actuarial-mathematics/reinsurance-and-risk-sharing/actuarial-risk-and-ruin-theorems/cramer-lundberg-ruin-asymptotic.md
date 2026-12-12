# Cramer-Lundberg exponential asymptotic of ruin probability

In the classical compound Poisson risk model, when the adjustment equation below has a positive root with a finite tilted mean, the ruin probability decays exactly exponentially at the adjustment-coefficient rate, with an explicit limiting constant determined by the claim distribution.

**Setting.** In the classical risk model the surplus is $U_t=u+ct-\sum_{i=1}^{N_t}X_i$ with initial capital $u\ge 0$, a Poisson process $N$ of rate $\lambda>0$, and i.i.d. claims $X_i>0$ independent of $N$ with distribution function $F$ and mean $\mu\in(0,\infty)$. The premium rate is $c=(1+\theta)\lambda\mu$ with safety loading $\theta>0$. The ruin probability is $\psi(u)=P(\inf_{t\ge 0}U_t<0)$, and $F_I$ is the integrated-tail distribution of $F$.

Assume there is $R>0$ with

$$
\int_0^\infty e^{Rx}\,dF_I(x)=1+\theta,
$$

equivalently $\lambda(M(R)-1)=cR$ with $M(r)=\int_0^\infty e^{rx}\,dF(x)$, and that $M'(R)=\int_0^\infty xe^{Rx}\,dF(x)<\infty$.

**Theorem (Cramér 1930; Lundberg).**

$$
\lim_{u\to\infty}e^{Ru}\,\psi(u)=C=\frac{\theta\mu}{M'(R)-(1+\theta)\mu}\in(0,1],
$$

where the denominator is positive by strict convexity of $r\mapsto\lambda(M(r)-1)-cr$. Moreover the Lundberg inequality $\psi(u)\le e^{-Ru}$ holds for all $u\ge 0$. For exponential claims, $\psi(u)=(1+\theta)^{-1}e^{-Ru}$ with $R=\theta/((1+\theta)\mu)$.

## Expansion

- Condition on the first ladder epoch to obtain the defective renewal equation $\psi(u)=\frac{1}{1+\theta}\overline{F_I}(u)+\frac{1}{1+\theta}\int_0^u\psi(u-y)\,dF_I(y)$.
- Multiply by $e^{Ru}$; the choice of $R$ turns the kernel $\frac{1}{1+\theta}e^{Ry}\,dF_I(y)$ into a proper probability distribution.
- Apply the key renewal theorem, using direct Riemann integrability of $e^{Ru}\overline{F_I}(u)$ and finiteness of the tilted mean from $M'(R)<\infty$, and evaluate the constant.
- Prove the Lundberg inequality by induction on the number of claims or by the exponential martingale $e^{-RU_t}$.

## Depends on

- [Ladder-height (integrated-tail) distribution](ladder-height-distribution.md)

## Proof depends on

- [Pollaczek-Khinchine formula for the ruin probability](pollaczek-khinchine-ruin-formula.md)

## Sources

- H. Cramér, On the Mathematical Theory of Risk, Skandia Jubilee Volume, Stockholm (1930)
- [S. Asmussen, H. Albrecher, Ruin Probabilities, 2nd ed., World Scientific (2010)](https://doi.org/10.1142/7431)
