# Discounted utility over dated outcomes

A discounted utility preference ranks dated outcomes $(x,t)$ by the present value $\delta^{t}u(x)$: one instantaneous utility is weighted by a geometric discount factor, so delays matter only through a constant per-period rate of impatience.

**Setting.** Let $X\subseteq\mathbb{R}$ be an interval of outcomes with $0\in X$, where $0$ is the status quo, and let $T=[0,\infty)$ be the set of dates. A time preference is a binary relation $\succsim$ on $X\times T$; $(x,t)$ means receiving $x$ at date $t$.

**Definition (Discounted utility).** The relation $\succsim$ has a discounted utility representation if there are a discount factor $\delta\in(0,1)$ and a continuous, strictly increasing $u:X\to\mathbb{R}$ with $u(0)=0$ such that for all $(x,s),(y,t)\in X\times T$

$$
(x,s)\succsim(y,t)\iff\delta^{s}u(x)\ge\delta^{t}u(y).
$$

**Conventions.** The normalization $u(0)=0$ makes the status quo indifferent across dates. The representation is unchanged by $u\mapsto au$ with $a>0$ and by the joint change $(\delta,u)\mapsto(\delta^{k},\operatorname{sgn}(u)|u|^{k})$ with $k>0$, so the numerical value of $\delta$ is not identified from $\succsim$ alone. Every such preference is stationary: $(x,s)\sim(y,t)$ implies $(x,s+r)\sim(y,t+r)$ for all $r\ge0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Fishburn and Rubinstein (1982), Time Preference, International Economic Review 23](https://doi.org/10.2307/2526382)
