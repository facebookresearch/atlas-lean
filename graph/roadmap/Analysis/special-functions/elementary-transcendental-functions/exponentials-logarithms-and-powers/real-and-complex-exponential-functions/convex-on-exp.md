# Convexity of the real exponential

The real exponential function is convex on $\mathbb{R}$: for all real numbers $x$ and $y$ and every $t \in [0, 1]$,

$$
e^{(1 - t) x + t y} \le (1 - t) e^{x} + t e^{y}.
$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the result: [`convexOn_exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L62 "convexOn_exp").
