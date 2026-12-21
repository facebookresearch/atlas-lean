# A basis for quotients of nested left ideals in an Ore ring

Let $K$ be a field, $\sigma:K\to K$ an injective unital ring endomorphism and $\delta:K\to K$ an additive map satisfying $\delta(ab)=\sigma(a)\delta(b)+\delta(a)b$ for $a,b\in K$. Write $A=K[X;\sigma,\delta]$ for the polynomial ring with coefficients on the left and multiplication given by $Xa=\sigma(a)X+\delta(a)$ for $a\in K$. The degree of a nonzero polynomial is its largest exponent with nonzero coefficient.

For $t\in A$, let $At=\{ut:u\in A\}$. Suppose $p,q\in A$ are nonzero and $Ap\subseteq Aq$. Then $\deg q\leq\deg p$, and the following family is a basis of the quotient $Aq/Ap$ as a left $K$-vector space:

$$
\bigl(X^i q+Ap\bigr)_{0\leq i<\deg p-\deg q}.
$$

The index $i$ ranges over integers. At equal degrees the quotient is zero and the basis is empty.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Submodule](../../../modules/submodule.md)
- [Quotient module](../../../modules/quotient-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)

## Expansion

For nonzero $h\in A$, the remaining facts are $K$-linearity of the right remainder map modulo $h$ and the equality of its kernel with $Ah$.

## Sources

- The basis theorem is derived here. For the ring and degree conventions only: ATLAS, `MathlibExt.Algebra.OreExtension`, definitions `SigmaDerivation`, `OreExtension` and `OreExtension.natDegree`.
- For the quotient and basis conventions only: Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Submodule.Quotient.mk` in `Mathlib.LinearAlgebra.Quotient.Defs` and `Module.Basis` in `Mathlib.LinearAlgebra.Basis.Defs`.
