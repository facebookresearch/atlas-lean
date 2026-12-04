# Weierstrass division data for a local ring

Let $A$ be a commutative local ring with maximal ideal $\mathfrak m$, $f,g,q\in A[[x]]$, and $r\in A[x]$. Local Weierstrass division data are the division data at $\mathfrak m$: $f=gq+r$ and

$$
\deg(r)<\operatorname{toNat}\bigl(\operatorname{ord}(g\bmod\mathfrak m)\bigr).
$$

Here infinite order is sent to zero and $\deg(0)=-\infty$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean), PowerSeries.IsWeierstrassDivision, exact source declaration at line 119; full defining fields or proof inspected.
