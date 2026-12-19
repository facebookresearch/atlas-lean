# Counting roots after extending coefficients to an algebraically closed field

Let $R$ be a commutative ring with identity and $L$ an algebraically closed field with an $R$-algebra structure. Suppose $p\in R[X]$ has a leading coefficient that is a unit of $R$. Let $\Omega_L(p)$ be the multiset of roots in $L$ of the polynomial obtained by applying $R\to L$ to the coefficients of $p$. Then

$$
\#\Omega_L(p)=\deg_{\mathbb N} p.
$$

The count includes multiplicity. The degree is taken before extending coefficients, with natural degree zero for the zero polynomial. The structure map need not be injective.

## Sources

- Mathlib, [`IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L138-L141 "IsAlgClosed.card_aroots_eq_natDegree_of_isUnit_leadingCoeff"). For the conventions in the statement: [`Polynomial.natDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51-L52 "Polynomial.natDegree"), [`Polynomial.leadingCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L55-L56 "Polynomial.leadingCoeff"), [`Polynomial.aroots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L496-L497 "Polynomial.aroots"), [`Polynomial.roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L55-L58 "Polynomial.roots"), [`Polynomial.count_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L96-L100 "Polynomial.count_roots").
