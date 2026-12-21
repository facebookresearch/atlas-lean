# First-order periodic averaging

Let $n\ge1$ and let $f:\mathbb R^n\times\mathbb R\to\mathbb R^n$ be $C^1$, $2\pi$-periodic in time and globally Lipschitz in the state uniformly in time. Compare $x'=\varepsilon f(x,t)$ with the equation using the time average of $f$ over a period, both starting at $x_0\in\mathbb R^n$ at time zero. For $r>0$ let $M_r$ be the supremum of the Euclidean norm $\|f(x,t)\|$ over all times and $\|x-x_0\|<r$. If $0<M_r<\infty$, both solutions exist and differ by at most $C\varepsilon$ for $|t|\le r/(M_r\varepsilon)$, with one $C$ for all sufficiently small positive $\varepsilon$.

## Idea

The mean is taken with the state held fixed, whereas a trajectory changes state during a cycle. The estimate measures the effect of this distinction over a time interval that grows as the perturbation shrinks.

## Statements

- [Error over the averaging time scale](averaging-estimate.md)
- [Periodic primitives and vanishing mean](periodic-primitive.md) — the solvability test for a first-order correction.
- [Averaged drift in the two-time expansion](averaged-drift.md) — the condition on the slow profile, distinct from an error estimate.

## In Mathlib

- [Integral over a translated period](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean#L344 "Function.Periodic.intervalIntegral_add_eq")
