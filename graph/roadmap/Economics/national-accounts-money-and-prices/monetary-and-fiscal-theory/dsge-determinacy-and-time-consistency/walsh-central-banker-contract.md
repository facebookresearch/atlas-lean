# Walsh optimal central banker contract

A linear inflation penalty in the central banker's contract removes the discretionary inflation bias without distorting the response to privately observed supply shocks, so the banker implements the full commitment outcome.

**Setting.** In the [natural-rate policy game](natural-rate-monetary-policy-game.md) with $a,\lambda,k>0$, the banker privately observes $\varepsilon$ and minimizes $L(\pi,y)+t(\pi)$, where the contract $t$ may depend only on realized inflation. Expectations are formed before $\varepsilon$ is realized.

**Theorem (Walsh 1995).** With the linear contract

$$
t(\pi)=c\,\pi,\qquad c=\lambda ak,
$$

the unique discretionary equilibrium has $\pi^e=0$ and $\pi(\varepsilon)=-\frac{\lambda a}{1+\lambda a^2}\varepsilon$, which is the commitment policy; expected social loss equals the commitment loss. For a general constant $c$ the equilibrium has $\pi^e=\lambda ak-c$ and the same state-contingent response.

**Proof sketch.** The banker's first-order condition $\pi+c+\lambda a\left(a(\pi-\pi^e)+\varepsilon-k\right)=0$ gives, after taking expectations, $\pi^e=\lambda ak-c$, and the coefficient on $\varepsilon$ is $-\lambda a/(1+\lambda a^2)$ for every $c$.

## Depends on

- [Natural-rate monetary policy game](natural-rate-monetary-policy-game.md)

## Proof depends on

- [Barro-Gordon discretionary inflation bias](barro-gordon-inflation-bias.md)

## Sources

- Carl E. Walsh, Optimal contracts for central bankers, American Economic Review 85(1), 150-167, 1995; bibliographic record in the [RePEc listing of Carl E. Walsh's works](https://ideas.repec.org/e/pwa23.html)
- Related framework: Robert J. Barro and David B. Gordon, A positive theory of monetary policy in a natural rate model, Journal of Political Economy 91(4), 589-610, 1983: [doi:10.1086/261167](https://doi.org/10.1086/261167)
