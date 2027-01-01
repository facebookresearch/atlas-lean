# Arellano default set properties

In the quantitative sovereign default model, default sets grow with debt, default at an endowment implies default at every lower one when shocks are i.i.d., default costs no output and exclusion is permanent, and bond prices are weakly decreasing in debt.

**Setting.** Take the [Sovereign default economy](sovereign-default-economy.md) with $\theta\in[0,1]$ and Arellano's output cost $h(y)=\min\{y,\hat y\}$ for a threshold $\hat y>0$. Recall $B<0$ is debt and $D(B)$ is the default set.

**Theorem (Arellano 2008).**

1. If $B^1\le B^2$, then $D(B^2)\subseteq D(B^1)$: more debt enlarges the default set.
2. In the i.i.d. case with no output loss in default ($h(y)=y$) and permanent exclusion ($\theta=0$), $y^1<y^2$ and $y^2\in D(B)$ imply $y^1\in D(B)$ (Arellano, Propositions 2–3).
3. The price $q(B',y)$ is nondecreasing in $B'$, and wherever strictly positive, its yield $1/q(B',y)-1$ is nonincreasing in $B'$.

## Expansion

- Show $v^{c}(B,y)$ is nondecreasing in $B$ while $v^{d}$ does not depend on $B$; part 1 follows from the definition of $D(B)$.
- With i.i.d. shocks continuation values do not depend on current $y$, and with no output loss and permanent exclusion comparing current utilities at the two endowments gives part 2.
- Part 3: $\delta(B',y)$ is nonincreasing in $B'$ by part 1, and $q=(1-\delta)/(1+r)$.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Arellano (2008), Default Risk and Income Fluctuations in Emerging Economies, American Economic Review 98(3), 690-712](https://doi.org/10.1257/aer.98.3.690)
