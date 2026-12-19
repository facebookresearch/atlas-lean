# Iteration of a self-map

Let $A$ be a type, possibly a proposition, and let $f:A\to A$. Its iterates $f^{[r]}:A\to A$, indexed by natural numbers $r$, are defined for $x\in A$ by

$$
f^{[0]}(x)=x,\qquad f^{[r+1]}(x)=f^{[r]}(f(x)).
$$

## Sources

- Mathlib, [`Nat.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L40-L42 "Nat.iterate").
