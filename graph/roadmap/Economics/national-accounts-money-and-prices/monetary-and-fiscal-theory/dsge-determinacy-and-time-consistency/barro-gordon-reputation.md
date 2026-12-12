# Barro-Gordon reputational equilibria

In the repeated natural-rate game with trigger-strategy expectations, an inflation rate is sustainable exactly when the one-period temptation to inflate does not exceed the discounted enforcement cost, and the best sustainable rate lies strictly between commitment and discretion.

**Setting.** Deterministic repeated version of the [natural-rate policy game](natural-rate-monetary-policy-game.md) with the Barro-Gordon per-period loss $z_t=\frac{a}{2}\pi_t^2-b(\pi_t-\pi^e_t)$, $a,b>0$, discount factor $\beta\in(0,1)$. Discretionary inflation is $\pi^d=b/a$; commitment inflation is $0$. Expectations follow the trigger rule: $\pi^e_t=\hat\pi$ if $\pi_{t-1}=\pi^e_{t-1}$, and $\pi^e_t=\pi^d$ for one period after a deviation.

**Theorem (Barro and Gordon 1983).** For $\hat\pi\in[0,\pi^d]$, the temptation and enforcement are

$$
T(\hat\pi)=\frac{a}{2}\left(\pi^d-\hat\pi\right)^2,\qquad E(\hat\pi)=\beta\,\frac{a}{2}\left((\pi^d)^2-\hat\pi^2\right),
$$

and $\hat\pi$ is sustainable iff $T(\hat\pi)\le E(\hat\pi)$, i.e. iff $\hat\pi\ge\pi^*$ where

$$
\pi^*=\frac{b}{a}\cdot\frac{1-\beta}{1+\beta}.
$$

Thus the best sustainable rate satisfies $0<\pi^*<\pi^d$.

**Proof sketch.** Given $\pi^e=\hat\pi$ the best deviation is $\pi^d$, giving $T$; deviating raises next period's loss from $z(\hat\pi,\hat\pi)$ to $z(\pi^d,\pi^d)$, giving $E$. For $\hat\pi<\pi^d$ divide $T\le E$ by $\frac{a}{2}(\pi^d-\hat\pi)>0$ to get $\pi^d-\hat\pi\le\beta(\pi^d+\hat\pi)$.

## Depends on

- [Natural-rate monetary policy game](natural-rate-monetary-policy-game.md)

## Proof depends on

- [Barro-Gordon discretionary inflation bias](barro-gordon-inflation-bias.md)

## Sources

- Robert J. Barro and David B. Gordon, Rules, discretion and reputation in a model of monetary policy, Journal of Monetary Economics 12(1), 101-121, 1983: [doi:10.1016/0304-3932(83)90051-x](https://doi.org/10.1016/0304-3932(83)90051-x)
