# Multivariate evaluation through an algebra map

Let $R$ be a commutative semiring with identity, $A$ and $B$ commutative semirings that are $R$-algebras, and $i:A\to B$ an $R$-algebra homomorphism. For any index type $J$, assignment $a:J\to A$ and polynomial $P\in R[X_j:j\in J]$,

$$
i\bigl(P((a_j)_{j\in J})\bigr)=P((i(a_j))_{j\in J}).
$$

The coefficients are evaluated by the structure maps into $A$ on the left and $B$ on the right. The index type need not be finite or nonempty.

## Sources

- Mathlib, [`MvPolynomial.comp_aeval_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L614-L617 "MvPolynomial.comp_aeval_apply"). For the conventions in the statement: [`MvPolynomial.aeval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L571-L572 "MvPolynomial.aeval").
