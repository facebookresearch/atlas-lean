# Trace form of a representation of a Lie algebra

Let $R$ be a commutative ring, $L$ an $R$-Lie algebra, and $M$ an $L$-module with action $\rho(x)$ on $M$. Its *trace form* is the $R$-bilinear form

$$
B_M(x,y)=\operatorname{tr}_R\bigl(\rho(x)\circ\rho(y)\bigr),\qquad x,y\in L.
$$

Here the trace is computed in a finite basis of $M$ over $R$ when one exists, and is zero otherwise.

## Sources

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LieModule.traceForm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L55) and [`LieModule.traceForm_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/TraceForm.lean#L58) for the form and its evaluation; [`LinearMap.trace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Trace.lean#L75) for the trace, including the convention when no finite basis exists.
