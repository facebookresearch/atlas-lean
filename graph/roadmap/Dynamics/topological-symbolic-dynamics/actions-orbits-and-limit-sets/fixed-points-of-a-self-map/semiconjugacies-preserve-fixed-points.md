# Semiconjugacies preserve fixed points

Let $f:X\to X$ and $g:Y\to Y$ be self-maps. Suppose $u:X\to Y$ satisfies $u(f(x))=g(u(x))$ for every $x\in X$. Then $u$ sends the fixed points of $f$ to fixed points of $g$: whenever $f(x)=x$, we have $g(u(x))=u(x)$.

## Sources

- Mathlib, [`Function.Semiconj.mapsTo_fixedPoints`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/FixedPoints/Basic.lean#L111-L112).
