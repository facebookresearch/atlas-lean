# Rogoff conservative central banker

Delegating discretionary policy to a central banker who weighs output less, relative to inflation, than society does lowers the inflation bias but weakens stabilization; with supply shocks the socially optimal banker is strictly more conservative than society but not infinitely so.

**Setting.** In the [natural-rate policy game](natural-rate-monetary-policy-game.md) with $a,\lambda,k>0$ and $\sigma^2>0$, society's loss uses weight $\lambda$; the banker sets $\pi$ under discretion with loss weight $s\in[0,\infty)$ on output. Let $V(s)$ be society's expected loss in the resulting equilibrium.

**Theorem (Rogoff 1985).** Under weight $s$, $\pi=sak-\frac{sa}{1+sa^2}\varepsilon$ and $y-y^n=\frac{\varepsilon}{1+sa^2}$, so

$$
V(s)=\frac{1}{2}a^2k^2s^2+\frac{\sigma^2}{2}\cdot\frac{a^2s^2+\lambda}{(1+a^2s)^2}+\frac{\lambda k^2}{2}.
$$

$V$ attains its minimum on $[0,\infty)$, every minimizer $s^*$ satisfies $0<s^*<\lambda$, and $s^*\to0$ as $\sigma^2\to0$.

**Proof sketch.** $V'(s)=a^2k^2s+\sigma^2a^2(s-\lambda)/(1+a^2s)^3$; $V'(0)=-\sigma^2a^2\lambda<0$ and $V'(s)\ge a^2k^2s>0$ for $s\ge\lambda$, and $V$ is continuous with $V(s)\to\infty$, so minimizers exist and lie in $(0,\lambda)$.

## Depends on

- [Natural-rate monetary policy game](natural-rate-monetary-policy-game.md)

## Proof depends on

- [Barro-Gordon discretionary inflation bias](barro-gordon-inflation-bias.md)

## Sources

- Kenneth Rogoff, The optimal degree of commitment to an intermediate monetary target, Quarterly Journal of Economics 100(4), 1169-1189, 1985: [doi:10.2307/1885679](https://doi.org/10.2307/1885679)
