# Pointwise bounds for the uniform distance

Let $X$ be a compact topological space and $(Y,d)$ a pseudometric space. For continuous maps $f,g:X\to Y$ and a real bound $r\ge 0$, the uniform distance satisfies

$$d_\infty(f,g)\le r\quad\Longleftrightarrow\quad d(f(x),g(x))\le r\ \text{for every }x\in X.$$

No nonemptiness assumption is made on $X$; if it is empty, the uniform distance is zero.

## Sources

- The mathlib Community, *mathlib4*, [`ContinuousMap.dist_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Compact.lean#L118-L120), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
