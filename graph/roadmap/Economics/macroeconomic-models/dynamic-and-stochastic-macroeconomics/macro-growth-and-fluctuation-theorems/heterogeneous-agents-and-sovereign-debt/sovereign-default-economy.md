# Sovereign default economy

A sovereign default economy is a small open endowment economy whose government borrows from risk-neutral foreign lenders with one-period bonds, cannot commit to repay, and on default loses market access and some output, so bond prices reflect default probabilities.

**Setting.** The endowment $y_t$ follows a Markov chain on a finite set $Y\subset(0,\infty)$ with transition $\Pi(y,y')$. The government maximizes $\mathbb{E}_0\sum_t\beta^t u(c_t)$ with $\beta\in(0,1)$ and $u$ continuous, strictly increasing and strictly concave. Bond holdings are $B\in\mathcal{B}$, a compact set containing $0$, with $B<0$ denoting debt. Lenders are risk neutral with gross risk-free rate $1+r$, $r>0$.

**Definition (Recursive default equilibrium).** Given a bond price schedule $q(B',y)\ge0$, the value of the option to default is $v^{o}(B,y)=\max\{v^{c}(B,y),v^{d}(y)\}$, where the value of repaying is

$$
v^{c}(B,y)=\max_{B'\in\mathcal{B}}\Big\{u\big(y+B-q(B',y)B'\big)+\beta\,\mathbb{E}\left[v^{o}(B',y')\mid y\right]\Big\},
$$

over $B'$ with nonnegative consumption, with $v^{c}(B,y)=-\infty$ if there is no feasible repayment choice. The value of defaulting is

$$
v^{d}(y)=u\big(h(y)\big)+\beta\,\mathbb{E}\left[\theta v^{o}(0,y')+(1-\theta)v^{d}(y')\mid y\right],
$$

with defaulting output $0<h(y)\le y$ and re-entry probability $\theta\in[0,1]$ ($\theta=0$ is permanent exclusion). The default set is $D(B)=\{y: v^{c}(B,y)<v^{d}(y)\}$ (ties are resolved by repayment), the default probability is $\delta(B',y)=\sum_{y'\in D(B')}\Pi(y,y')$, and lenders break even:

$$
q(B',y)=\frac{1-\delta(B',y)}{1+r}.
$$

An equilibrium is a fixed point of value functions, policies and $q$ satisfying these conditions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Eaton and Gersovitz (1981), Debt with Potential Repudiation: Theoretical and Empirical Analysis, Review of Economic Studies 48(2), 289-309](https://doi.org/10.2307/2296886)
- [Arellano (2008), Default Risk and Income Fluctuations in Emerging Economies, American Economic Review 98(3), 690-712](https://doi.org/10.1257/aer.98.3.690)
