# Strict separation of disjoint closed and compact convex sets

Let $E$ be a real locally convex topological vector space, not necessarily
Hausdorff. Suppose $S,T\subseteq E$ are disjoint convex sets, $S$ is closed
and $T$ is compact. Either set may be empty.

There are a continuous linear functional $f:E\to\mathbb R$ and real numbers
$u<v$ such that

$$
\bigl(\forall s\in S,\ f(s)<u\bigr)
\quad\text{and}\quad
\bigl(\forall t\in T,\ v<f(t)\bigr).
$$

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [geometric_hahn_banach_closed_compact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L217-L221), with the [ambient space assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L86-L90) and [local convexity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/Separation.lean#L193).
