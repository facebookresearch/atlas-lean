# Interval dominance order

The interval dominance order compares two real objective functions on a chain by asking single-crossing comparisons only on intervals where the first function peaks at the right endpoint. It weakens the single crossing order while still delivering monotone argmax comparisons.

**Setting.** Let $X\subseteq\mathbb{R}$ with its usual order, and let $f,g:X\to\mathbb{R}$. For $x'<x''$ in $X$ write $[x',x'']=\{x\in X: x'\le x\le x''\}$.

**Definition (single crossing order).** $g$ dominates $f$ by single crossing if for all $x'<x''$ in $X$, $f(x'')\ge f(x')$ implies $g(x'')\ge g(x')$, and $f(x'')>f(x')$ implies $g(x'')>g(x')$.

**Definition (interval dominance order).** $g$ interval-dominates $f$, written $g\succeq_I f$, if for all $x'<x''$ in $X$ such that

$$
f(x'')\ge f(x)\quad\text{for every }x\in[x',x''],
$$

one has $g(x'')\ge g(x')$, and moreover $g(x'')>g(x')$ whenever $f(x'')>f(x')$. A family $\{f(\cdot,t)\}_{t\in T}$ indexed by a poset $T$ is IDO-ordered if $f(\cdot,t'')\succeq_I f(\cdot,t')$ whenever $t''\ge t'$.

**Definition (strong set order).** For $S',S''\subseteq X$, $S''$ dominates $S'$ in the strong set order if $x'\in S'$ and $x''\in S''$ imply $\max\{x',x''\}\in S''$ and $\min\{x',x''\}\in S'$.

Single crossing dominance implies interval dominance, since the interval condition only restricts the premise.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Quah and Strulovici (2012), Aggregating the Single Crossing Property, Econometrica 80, 2333–2348](https://doi.org/10.3982/ecta9869)
- [Milgrom and Segal (2002), Envelope Theorems for Arbitrary Choice Sets, Econometrica 70, 583–601 (related background on parametrized optimization)](https://doi.org/10.1111/1468-0262.00296)
- The order was introduced in Quah and Strulovici (2009), Comparative statics, informativeness, and the interval dominance order, Econometrica 77, 1949–1992.
