# Tirole asset bubbles in OLG

In Diamond's overlapping-generations economy, a pure asset bubble can exist only if the bubbleless steady state is dynamically inefficient; in the strictly inefficient case there is a unique path, for the given initial capital, with a bubble that remains positive relative to the economy asymptotically and drives capital to the golden rule; smaller positive bubbles may vanish relative to the economy.

**Setting.** Use the Diamond economy of the [dynamic inefficiency page](diamond-olg-dynamic-inefficiency.md) without debt, together with an intrinsically useless asset carrying a [rational bubble](rational-bubble.md) of per-young value $b_t\ge0$. Equilibrium paths satisfy

$$
(1+n)k_{t+1}+b_t=s\big(w(k_t),f'(k_{t+1})\big),\qquad b_{t+1}=\frac{f'(k_{t+1})}{1+n}\,b_t .
$$

Assume, as Tirole does, that the bubbleless dynamics have a unique globally stable steady state $k^*>0$ and that the system above satisfies his monotonicity and regularity conditions.

**Theorem (Tirole 1985).**

1. If $f'(k^*)>1+n$, every equilibrium has $b_t=0$ for all $t$.
2. If $f'(k^*)<1+n$, there is $\bar b_0>0$ such that: the path from $b_0=\bar b_0$ converges to $(k_{GR},\bar b)$ with $f'(k_{GR})=1+n$ and $\bar b>0$; paths with $0<b_0<\bar b_0$ converge to $(k^*,0)$; and no equilibrium starts from $b_0>\bar b_0$.

## Expansion

- If $f'(k^*)>1+n$, any positive bubble grows per young at a factor bounded above one along feasible paths, eventually exceeding saving.
- If $f'(k^*)<1+n$, analyse the phase diagram in $(k,b)$: the locus $b_{t+1}=b_t$ is $k=k_{GR}$ and the steady state $(k_{GR},\bar b)$ is a saddle.
- The stable manifold of the saddle meets the initial line $k=k_0$ at a unique $\bar b_0$; monotonicity orders the remaining paths.

## Depends on

- [Rational bubble](rational-bubble.md)
- [Diamond dynamic inefficiency of competitive OLG](diamond-olg-dynamic-inefficiency.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)
- [Diamond dynamic inefficiency of competitive OLG](diamond-olg-dynamic-inefficiency.md)

## Sources

- [Tirole (1985), Asset Bubbles and Overlapping Generations, Econometrica 53(6), 1499-1528](https://doi.org/10.2307/1913232)
