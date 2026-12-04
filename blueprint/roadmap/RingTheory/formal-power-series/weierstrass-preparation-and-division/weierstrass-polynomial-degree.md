# The Weierstrass polynomial degree equals residue order

Let $A$ be a commutative local ring and let $g=fh$ be a Weierstrass factorization. Then

$$
\operatorname{natDegree}(f)=\operatorname{toNat}\bigl(\operatorname{ord}(g\bmod\mathfrak m)\bigr).
$$

The factorization condition ensures that the residue of $g$ is nonzero.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean), PowerSeries.IsWeierstrassFactorization.natDegree_eq_toNat_order_map, exact source declaration at line 722; full defining fields or proof inspected.
