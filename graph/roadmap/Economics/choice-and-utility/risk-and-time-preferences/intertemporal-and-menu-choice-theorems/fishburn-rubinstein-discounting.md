# Fishburn–Rubinstein discounted utility theorem

Order, monotonicity, continuity, impatience and stationarity characterize exponential discounting of dated outcomes; without stationarity, a Thomsen cancellation condition still yields a product representation with a decreasing discount function.

**Setting.** Let $X\subseteq[0,\infty)$ be a nondegenerate interval with $0\in X$ and $T=[0,\infty)$, and let $\succsim$ be a relation on $X\times T$. Axioms: (A1) $\succsim$ is a weak order; (A2) $x>y$ implies $(x,t)\succ(y,t)$; (A3) for each $(y,s)$ the sets $\{(x,t):(x,t)\succsim(y,s)\}$ and $\{(x,t):(y,s)\succsim(x,t)\}$ are closed; (A4) impatience: $s<t$ and $x>0$ imply $(x,s)\succ(x,t)$, and $(0,s)\sim(0,t)$ for all $s,t$; (A5) stationarity: $(x,t)\sim(y,t+r)$ implies $(x,t')\sim(y,t'+r)$ for all $t,t',r\ge0$. Thomsen condition: $(x,t)\sim(y,s)$ and $(y,r)\sim(z,t)$ imply $(x,r)\sim(z,s)$.

**Theorem (Fishburn and Rubinstein 1982).** (a) If A1–A5 hold, then for every $\delta\in(0,1)$ there is a continuous, strictly increasing $u:X\to\mathbb{R}$ with $u(0)=0$ such that

$$
(x,s)\succsim(y,t)\iff\delta^{s}u(x)\ge\delta^{t}u(y).
$$

(b) If A1–A4 and the Thomsen condition hold, there are such a $u$ and a continuous, strictly decreasing $f:T\to(0,\infty)$ with $(x,s)\succsim(y,t)\iff f(s)u(x)\ge f(t)u(y)$.

## Expansion

- Restrict to positive outcomes and apply two-factor additive conjoint measurement, using the Thomsen condition, to get $\log u(x)+\log f(t)$.
- Extend the outcome utility to the status quo by continuity and set $u(0)=0$.
- Under stationarity, show $\log f$ satisfies Cauchy's equation on $T$; continuity and monotonicity give $f(t)=\delta^{t}$.
- Reach any prescribed $\delta\in(0,1)$ by the power transformation $(\delta,u)\mapsto(\delta^{k},\operatorname{sgn}(u)|u|^{k})$.

## Depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Sources

- [Fishburn and Rubinstein (1982), Time Preference, International Economic Review 23](https://doi.org/10.2307/2526382)
