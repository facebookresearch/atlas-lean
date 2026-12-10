# Purely inseparable algebra

Let $A$ be a commutative ring with identity and $B$ an associative unital $A$-algebra, with structure map $i:A\to B$; multiplication in $B$ need not commute. The algebra is *purely inseparable over $A$* if every element of $B$ is integral over $A$ and every element separable over $A$ belongs to $i(A)$.

Here integral means annihilated by a monic polynomial over $A$. For an integral element, separability uses its designated minimal polynomial (a monic annihilating polynomial of least degree): the polynomial and its formal derivative must generate the unit ideal of $A[X]$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.15, p. 39, for algebraic extensions of fields; it does not define pure inseparability for general ring algebras.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L105 "IsPurelyInseparable"), [minpoly](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/Basic.lean#L40 "minpoly"), [IsSeparable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L536 "IsSeparable"), [Polynomial.Separable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L41 "Polynomial.Separable").
