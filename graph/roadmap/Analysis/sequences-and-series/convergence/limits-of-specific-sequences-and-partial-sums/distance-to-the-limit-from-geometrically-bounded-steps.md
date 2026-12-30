# Distance to the limit from geometrically bounded steps

Let $(X,d)$ be a pseudometric space and let $(u_n)_{n\ge 0}$ be a sequence in $X$. Let $r,C\in\mathbb R$ with $r<1$. Suppose that

$$
d(u_n,u_{n+1})\le C r^n\qquad(n\ge 0).
$$

If $u_n$ converges to $a\in X$, then for every $n\ge 0$,

$$
d(u_n,a)\le \frac{C r^n}{1-r}.
$$

There is no separate sign condition on $C$ or $r$, and $r^0=1$ even for $r=0$.

## Sources

- Mathlib, [`dist_le_of_le_geometric_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L539-L545), [hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Basic.lean#L510-L514).
