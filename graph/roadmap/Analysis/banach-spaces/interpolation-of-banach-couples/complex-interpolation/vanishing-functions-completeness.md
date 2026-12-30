# Completeness of continuous functions vanishing at infinity

Let $X$ be a topological space and $(Y,d)$ a complete pseudometric space with a
distinguished point $0$. Write $C_0(X,Y)$ for the continuous maps $f:X\to Y$
such that for every $\varepsilon>0$ there is a compact set $K\subseteq X$ with
$d(f(x),0)<\varepsilon$ for all $x\notin K$.

Then $C_0(X,Y)$ is complete for the uniform pseudometric
$d_\infty(f,g)=\sup_{x\in X}d(f(x),g(x))$, taken to be zero for empty $X$.

## Sources

- Mathlib, [`ZeroAtInftyContinuousMap.instCompleteSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/ZeroAtInfty.lean#L439 "ZeroAtInftyContinuousMap.instCompleteSpace").
