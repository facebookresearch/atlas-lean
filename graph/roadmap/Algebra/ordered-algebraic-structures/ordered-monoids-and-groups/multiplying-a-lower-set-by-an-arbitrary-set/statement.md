# Multiplying a lower set by an arbitrary set

Let $G$ be a commutative group with a preorder for which multiplication by each group element preserves order. A subset $T$ is lower if $x\in T$ and $y\le x$ imply $y\in T$. If $T$ is lower and $S\subseteq G$ is arbitrary, the pointwise product $ST=\{st:s\in S,\ t\in T\}$ is lower. If either $S$ or $T$ is empty, then $ST$ is empty and hence is a lower set.

Source: Mathlib, [`IsLowerSet.mul_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/UpperLower.lean#L70 "IsLowerSet.mul_left").
