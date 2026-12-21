# The unique isomorphism of stem fields preserving the chosen root

Let $f\in F[X]$ be monic and irreducible over a field $F$. Suppose $(E,a)$ and $(E',b)$ are stem fields for $f$: $E=F[a]$, $E'=F[b]$, and $f(a)=f(b)=0$. There is exactly one field isomorphism $E\to E'$ that fixes $F$ and sends $a$ to $b$.

## Depends on

- [A stem field with its chosen root](stem-field-with-chosen-root.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [A simple algebraic extension is the polynomial ring modulo the minimal polynomial](../algebraic-extensions-and-degree/simple-algebraic-extension-as-quotient.md)
- [The minimal polynomial divides every polynomial vanishing at the element](minimal-polynomial-divides-annihilators.md): since the monic irreducible $f$ vanishes at the chosen root, its monic minimal polynomial is $f$.
- [A stem field with its chosen root](stem-field-with-chosen-root.md)
- [The residue class of the variable is a root](residue-class-is-a-root.md)
- [Powers of the generator form a basis of a simple algebraic extension](power-basis-of-a-simple-algebraic-extension.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Remarks

Mathlib constructs [an isomorphism between two adjoining presentations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsAdjoinRoot.lean#L198 "IsAdjoinRoot.algEquiv") and gives its [value on the chosen root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsAdjoinRoot.lean#L203 "IsAdjoinRoot.algEquiv_root"). Agreement of algebra maps on a power-basis generator is a separate [extensionality theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerBasis.lean#L132 "PowerBasis.algHom_ext").

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, “Stem fields,” p. 18, the isomorphism with the standard quotient and the concluding uniqueness assertion.
