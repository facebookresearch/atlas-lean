# Fixed points of a self-map

For a self-map $f:X\to X$, its fixed-point set consists of those $x\in X$ for which $f(x)=x$. No algebraic or topological assumptions on $X$ are needed.

## Idea

An orbit starting in this set is constant at every subsequent iterate. A periodic point whose least period is two or more is not fixed.

## Statements

- [The points left unchanged](the-points-left-unchanged.md) (`Function.fixedPoints`)
- [Semiconjugacies preserve fixed points](semiconjugacies-preserve-fixed-points.md) (`Function.Semiconj.mapsTo_fixedPoints`)

## In Mathlib

- [Persistence of a fixed point under iteration (`Function.IsFixedPt.iterate`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/FixedPoints/Basic.lean#L47 "Function.IsFixedPt.iterate").
- [Closing the set of nonfixed points to obtain the fixed support (`Function.fixedSupport`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/FixedPoints/Support.lean#L29 "Function.fixedSupport").
- [Closedness of the fixed-point set for a continuous self-map of a Hausdorff space (`isClosed_fixedPoints`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/FixedPoints/Topology.lean#L42 "isClosed_fixedPoints").
