# Barro-Gordon discretionary inflation bias

In the natural-rate policy game with an output target above the natural rate, discretion produces the commitment inflation rule plus a constant positive bias, leaves the distribution of output unchanged, and raises expected social loss.

**Setting.** Work in the [natural-rate policy game](natural-rate-monetary-policy-game.md) with $a>0$, $\lambda>0$, $k>0$ and shock variance $\sigma^2\ge0$.

**Theorem (Barro and Gordon 1983).** The discretionary equilibrium is unique and given by

$$
\pi^e=\lambda ak,\qquad \pi(\varepsilon)=\lambda ak-\frac{\lambda a}{1+\lambda a^2}\,\varepsilon .
$$

The commitment policy is $\pi^c(\varepsilon)=-\frac{\lambda a}{1+\lambda a^2}\varepsilon$ with $\mathbb{E}\pi^c=0$. In both regimes $y-y^n=\varepsilon/(1+\lambda a^2)$, and the expected loss under discretion exceeds that under commitment by exactly $\frac{1}{2}(\lambda ak)^2>0$.

**Proof sketch.** The first-order condition $\pi+\lambda a\left(a(\pi-\pi^e)+\varepsilon-k\right)=0$ is linear in $\pi$ with positive coefficient $1+\lambda a^2$; taking expectations and imposing $\pi^e=\mathbb{E}\pi$ gives $\pi^e=\lambda ak$. Under commitment, $\pi^e=\mathbb{E}\pi$ is internalized, so the mean of $\pi$ is $0$ and the state-contingent part is unchanged.

## Depends on

- [Natural-rate monetary policy game](natural-rate-monetary-policy-game.md)

## Proof depends on

- [Kydland-Prescott time inconsistency of optimal plans](kydland-prescott-time-inconsistency.md)

## Sources

- Robert J. Barro and David B. Gordon, A positive theory of monetary policy in a natural rate model, Journal of Political Economy 91(4), 589-610, 1983: [doi:10.1086/261167](https://doi.org/10.1086/261167)
