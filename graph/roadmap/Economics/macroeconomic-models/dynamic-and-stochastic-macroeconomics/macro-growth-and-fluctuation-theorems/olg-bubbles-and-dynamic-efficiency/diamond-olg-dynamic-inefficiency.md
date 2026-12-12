# Diamond dynamic inefficiency of competitive OLG

In Diamond's overlapping-generations economy with capital, a competitive steady state can lie above the golden rule; it is then Pareto inefficient, and a small amount of internal public debt lowers steady-state capital and raises steady-state welfare exactly when the interest rate is below the growth rate.

**Setting.** Population grows by the factor $1+n>0$. Each consumer works one unit when young and has utility $U(c_1,c_2)$, strictly increasing, strictly quasi-concave and $C^2$, with both goods normal and with positive marginal utilities at the consumption of the debt-free steady state. Output per worker is $f(k)$ with $f'>0$, $f''<0$ and Inada conditions; capital depreciates fully, so the gross return is $f'(k)$ and the wage is $w(k)=f(k)-kf'(k)$. Optimal saving is $s(w,R)$ with $0<s_w<1$. With public debt $b$ per young consumer, financed by a lump-sum tax $\tau=b\,(f'(k)-(1+n))/(1+n)$ on the young, a steady state $k^*>0$ solves $(1+n)k^*+b=s\big(w(k^*)-\tau,f'(k^*)\big)$. The golden rule $k_{GR}$ solves $f'(k_{GR})=1+n$.

**Theorem (Diamond 1965).**

1. If a debt-free competitive steady state satisfies $f'(k^*)<1+n$, the stationary allocation is not Pareto optimal: some feasible allocation makes every generation, including the initial old, strictly better off.
2. Suppose at the debt-free steady state $D:=(1+n)-s_R f''(k^*)>0$ and $0<-s_w k^*f''(k^*)/D<1$. Then $dk^*/db<0$ at $b=0$, and the derivative of steady-state lifetime utility with respect to $b$ at $b=0$ has the sign of $(1+n)-f'(k^*)$.

## Expansion

- Part 1: lower capital from $k^*$ to $k^*-\varepsilon$ permanently; per-worker consumption $f(k)-(1+n)k$ rises at every date because $f'(k)<1+n$ on $[k^*-\varepsilon,k^*]$, and the initial date releases $(1+n)\varepsilon$ extra; hand the gains to the old at each date.
- Part 2: differentiate the steady-state condition to get $dk^*\cdot\big(D+s_w k^*f''\big)=-db\cdot\big(1-s_w+s_w f'/(1+n)\big)$, both brackets positive under the stated stability condition.
- Differentiate indirect utility $V(w-\tau,f')$ using $dw=-kf''dk$ and the envelope condition; at $b=0$ the terms collect to $(f'-(1+n))$ times a negative multiple of $db$.

## Depends on

None.

## Proof depends on

None.

## Sources

Original paper: Peter A. Diamond (1965), National debt in a neoclassical growth model, American Economic Review 55(5), 1126-1150. Related records analysing the same production economy:

- [Galor and Ryder (1989), Existence, uniqueness, and stability of equilibrium in an overlapping-generations model with productive capital, Journal of Economic Theory 49(2), 360-375](https://doi.org/10.1016/0022-0531(89)90088-4)
- [Tirole (1985), Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1499-1528](https://doi.org/10.2307/1913232)
