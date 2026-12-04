# Weierstrass division data at an ideal

Let $A$ be a commutative ring, $I\subseteq A$ an ideal, $f,g,q\in A[[x]]$, and $r\in A[x]$. Put

$$
n=\operatorname{toNat}\bigl(\operatorname{ord}(g\bmod I)\bigr),
$$

where $\operatorname{toNat}(\infty)=0$. Weierstrass division data mean that $\deg(r)<n$ and $f=gq+r$, with $r$ viewed as a power series. The degree of the zero polynomial is $-\infty$. These data are defined even when the residue of $g$ is zero.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean), PowerSeries.IsWeierstrassDivisionAt, exact source declaration at line 113; full defining fields or proof inspected.
