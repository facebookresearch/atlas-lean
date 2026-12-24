# Algebra maps from a polynomial algebra are determined by the variables

Let $R$ be a commutative semiring with identity and $A$ a semiring with identity, not necessarily commutative. Give $A$ an $R$-algebra structure, with a unital homomorphism from $R$ into the center of $A$. Let $J$ be any set, possibly empty or infinite.

Suppose $f,g:R[X_j\mid j\in J]\to A$ are $R$-algebra homomorphisms from the polynomial algebra in commuting variables. Thus both maps preserve addition, multiplication, zero and one and send each coefficient to its image under the structure map. If $f(X_j)=g(X_j)$ for every $j\in J$, then $f=g$.

## Sources

- [Mathlib, `MvPolynomial.algHom_ext`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L435-L437).
