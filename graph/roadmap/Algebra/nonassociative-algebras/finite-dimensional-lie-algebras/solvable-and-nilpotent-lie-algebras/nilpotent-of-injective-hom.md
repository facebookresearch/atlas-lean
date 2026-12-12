# A Lie algebra that embeds in a nilpotent Lie algebra is nilpotent

Let $R$ be a commutative ring and let $L$ and $L'$ be [Lie algebras](lie-algebra.md) over $R$. If $L'$ is [nilpotent](nilpotent-lie-algebra.md) and $f \colon L \to L'$ is an injective homomorphism of Lie algebras, that is, an injective $R$-linear map with $f([x, y]) = [f(x), f(y)]$ for all $x, y \in L$, then $L$ is nilpotent. No finiteness is assumed.

## Remarks

Milne’s Proposition 2.5(a) takes $f$ to be the inclusion of a [Lie subalgebra](lie-subalgebra.md) in a finite-dimensional nilpotent Lie algebra over a field.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, §2, Proposition 2.5(a), p. 28, for finite-dimensional Lie algebras over a field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Function.Injective.lieAlgebra_isNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Nilpotent.lean#L830 "Function.Injective.lieAlgebra_isNilpotent"), in `Mathlib.Algebra.Lie.Nilpotent`.
