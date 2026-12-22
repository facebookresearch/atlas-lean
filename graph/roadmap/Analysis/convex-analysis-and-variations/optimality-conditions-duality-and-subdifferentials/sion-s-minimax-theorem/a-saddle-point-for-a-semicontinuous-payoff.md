# A saddle point for a semicontinuous payoff

Let $X,Y$ be nonempty compact convex subsets of real topological vector spaces $E,F$, and $f:E\times F\to\mathbb R$. For fixed $y\in Y$ assume $f(\cdot,y)$ is lower semicontinuous with convex sublevel sets on $X$; for fixed $x\in X$ assume $f(x,\cdot)$ is upper semicontinuous with convex superlevel sets on $Y$. Then there exist $a\in X$ and $b\in Y$ such that $f(a,y)\le f(x,b)$ for all $x\in X$ and $y\in Y$.

Source: Mathlib, [`Sion.exists_isSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sion.lean#L544 "Sion.exists_isSaddlePointOn").
