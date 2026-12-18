# Continuous differentiability on a set

Let $E,F$ be normed spaces over a nontrivially normed field $K$, $s\subseteq E$, and $f:E\to F$. To be $C^n$ on $s$ is to be $C^n$ **within $s$ at every $x\in s$**. For finite $n$, each such point has a relative neighbourhood with a Taylor family of continuous derivatives through order $n$; derivatives within the set need not be unique. No openness of $s$ is required and no regularity outside it is asserted.

Order $\infty$ means that the condition holds to every finite order, with neighbourhoods allowed to depend on the point and the order. Analytic order $\omega$ instead requires a local Taylor family of analytic order whose coefficient functions are analytic on that neighbourhood. It is not just the conjunction of the finite orders.

## Sources

- [Mathlib, `ContDiffOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L471 "ContDiffOn") and the [three order conventions for `ContDiffWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L130 "ContDiffWithinAt").
