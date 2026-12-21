# An injective coefficient map preserves root multiplicity

Let $A$ and $B$ be commutative rings with identity and let $\iota:A\to B$ be an injective unital ring homomorphism. For $f\in A[X]$, let $\iota_{\ast}f\in B[X]$ be obtained by applying $\iota$ to each coefficient. For every $a\in A$, the [root multiplicities](root-multiplicity.md) satisfy

$$
m_a(f)=m_{\iota(a)}(\iota_{\ast}f).
$$

This includes $f=0$, when both multiplicities are zero by convention.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.eq_rootMultiplicity_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L931-L945), with [`Polynomial.coeff_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Coeff.lean#L75-L83) for the coefficient map.
