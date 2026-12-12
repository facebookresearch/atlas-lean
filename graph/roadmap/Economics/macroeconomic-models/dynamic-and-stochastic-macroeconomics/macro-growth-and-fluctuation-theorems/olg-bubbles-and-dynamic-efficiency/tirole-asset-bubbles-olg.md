# Tirole asset bubbles in OLG

In Diamond's overlapping-generations economy, under the conditions below, which include geometric convergence when the return equals the growth factor, a pure asset bubble can exist only if the bubbleless steady state is dynamically inefficient, that is, if the return there is below the growth factor; in this case there is a unique path, for the given initial capital, with a bubble that remains positive relative to the economy asymptotically and drives capital to the golden rule; smaller positive bubbles may vanish relative to the economy.

**Setting.** Use the Diamond economy of the [dynamic inefficiency page](diamond-olg-dynamic-inefficiency.md) without debt, together with an intrinsically useless asset carrying a [rational bubble](rational-bubble.md) of per-young value $b_t\ge0$. Equilibrium paths satisfy

$$
(1+n)k_{t+1}+b_t=s\big(w(k_t),f'(k_{t+1})\big),\qquad b_{t+1}=\frac{f'(k_{t+1})}{1+n}\,b_t .
$$

Assume, as Tirole does, that the bubbleless dynamics have a unique globally stable steady state $k^*>0$ and that the system above satisfies his monotonicity and regularity conditions; in particular it determines $k_{t+1}$ as a continuous function of $(k_t,b_t)$ that increases in $k_t$ and strictly decreases in $b_t$.

**Theorem (after Tirole 1985).**

1. If $f'(k^*)>1+n$, every equilibrium has $b_t=0$ for all $t$. The same holds if $f'(k^*)=1+n$ and bubbleless paths converge to $k^*$ geometrically.
2. If $f'(k^*)<1+n$, there is $\bar b_0>0$ such that: the path from $b_0=\bar b_0$ converges to $(k_{GR},\bar b)$ with $f'(k_{GR})=1+n$ and $\bar b>0$; paths with $0<b_0<\bar b_0$ converge to $(k^*,0)$; and no equilibrium starts from $b_0>\bar b_0$.

## Expansion

- By monotonicity a path with a bubble has at every date at most the capital of the bubbleless path from the same $k_0$, which converges to $k^*$. So if $f'(k^*)>1+n$, any positive bubble eventually grows per young at a factor bounded away from one, and exceeds saving, which stays bounded.
- Let $f'(k^*)=1+n$ and $b_0>0$. If $k_t\le k^*$ at some date, then capital stays at or below $k^*$ and the bubble does not shrink from then on. So all later stocks are below $k^*$ by a fixed amount, and the bubble grows at a factor bounded away from one, which is impossible as before. If $k_t>k^*$ at all dates, then $k_t\to k^*$, and $b_t$ is at least $b_0$ times the product of the factors $f'/(1+n)$ along the bubbleless path. By geometric convergence this product has a positive limit. But with a bubble bounded away from $0$ and $k_t$ close to $k^*$, the next stock is below $k^*$, a contradiction.
- If $f'(k^*)<1+n$, analyse the phase diagram in $(k,b)$: the locus $b_{t+1}=b_t$ is $b_t=0$ or $k_{t+1}=k_{GR}$, and the steady state $(k_{GR},\bar b)$ is a saddle.
- The stable manifold of the saddle meets the initial line $k=k_0$ at a unique $\bar b_0$; monotonicity orders the remaining paths.

## Depends on

- [Rational bubble](rational-bubble.md)
- [Diamond dynamic inefficiency of competitive OLG](diamond-olg-dynamic-inefficiency.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)
- [Diamond dynamic inefficiency of competitive OLG](diamond-olg-dynamic-inefficiency.md)

## Sources

- [Tirole (1985), Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1499-1528](https://doi.org/10.2307/1913232)
