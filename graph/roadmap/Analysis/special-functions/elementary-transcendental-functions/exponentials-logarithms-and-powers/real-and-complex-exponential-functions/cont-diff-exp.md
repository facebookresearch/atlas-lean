# Regularity of the real exponential

The function $x\mapsto e^x$ on $\mathbb R$ is of class $C^r$ for every order
$r\in\{0,1,2,\ldots\}\cup\{\infty,\omega\}$. For finite $r$ this means
continuous derivatives through order $r$ (continuity for $r=0$); $C^\infty$
means smoothness and $C^\omega$ means real analyticity.

## Sources

- Mathlib, [`Real.contDiff_exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean#L271-L272) and the [orders of differentiability in `ContDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L1055-L1071).
