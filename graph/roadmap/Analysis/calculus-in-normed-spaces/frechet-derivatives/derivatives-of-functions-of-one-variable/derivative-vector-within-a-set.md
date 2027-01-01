# A derivative vector within a set

Let $K$ be a nontrivially normed field. Let $F$ be an additive commutative group with a topology and a $K$-module structure for which scalar multiplication is continuous. Let $f:K\to F$, $v\in F$, $S\subseteq K$ and $x\in K$.

The vector $v$ is a derivative of $f$ at $x$ within $S$ if the continuous linear map $h\mapsto h\cdot v$ is a Fréchet derivative at $x$ with the variable point tending to $x$ within $S$ and the base point fixed at $x$.

## Sources

- Mathlib, [`HasDerivWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L105-L124), in `Mathlib.Analysis.Calculus.Deriv.Basic`.
