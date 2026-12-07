# Perfectness of the complementary-degree wedge pairing

Let $M$ be a finite free module of rank $n$ over a commutative ring $R$, let $v:\bigwedge^n M\to R$ be an $R$-linear isomorphism, and let $k+l=n$. The pairing

$$
\bigwedge^k M\times\bigwedge^l M\longrightarrow R,\qquad (x,y)\longmapsto v(x\wedge y)
$$

is perfect: either argument, held fixed, defines a functional on the other exterior power, and the two resulting maps to dual modules are isomorphisms. In a basis of $M$, the only $l$-fold basis wedge with nonzero pairing against a given $k$-fold basis wedge over a nonzero ring is the wedge on the complementary indices. Its pairing is, up to sign, the image of the ordered top wedge under $v$, a unit. No metric is required.

## Sources

- Mathlib, [wedge pairing and its perfectness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/WedgePairing.lean#L129 "exteriorPower.instIsPerfPairWedgePairing").
