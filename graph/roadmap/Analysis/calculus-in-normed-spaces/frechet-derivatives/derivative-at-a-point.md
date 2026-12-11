# Fréchet derivative at a point

Let $E,F$ be modules with additive commutative group structures and topologies over a nontrivially normed field $K$. A continuous $K$-linear map $L:E\to F$ is a Fréchet derivative of $f:E\to F$ at $x$ if, as $z$ tends to $x$, the remainder $f(z)-f(x)-L(z-x)$ is little-$o$ of $z-x$ in the topological vector space sense. The base point $x$ stays fixed. For normed spaces this says that the norm of the remainder divided by $\|z-x\|$ tends to zero as $z\to x$ with $z\ne x$; it is not an estimate on arbitrary *pairs* of moving points.

## Sources

- [Mathlib, `HasFDerivAt` and its defining remainder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L122 "HasFDerivAt").
