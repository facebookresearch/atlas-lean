# Calcagno–Yang–O'Hearn decidability of quantifier-free separation logic

Validity of quantifier-free separation logic formulas built from points-to atoms, separating conjunction and the magic wand is decidable and PSPACE-complete, while adding quantifiers over locations makes validity undecidable.

**Theorem (Calcagno, Yang and O'Hearn, 2001).** Consider the assertion language over stacks and finite heaps with atoms $\mathrm{emp}$, $x \mapsto (y, z)$ (or a fixed number of fields), equalities $x = y$, Boolean connectives, separating conjunction $*$ and separating implication $-\!\!*$, interpreted over a countably infinite set of locations. Validity of quantifier-free formulas of this language is decidable and $\mathrm{PSPACE}$-complete, and so is satisfiability. If first-order quantifiers over locations are added, validity is not recursively enumerable, hence undecidable.

## Expansion

The upper bound proves a small model property: a quantifier-free formula is valid iff it holds in all heaps of size bounded polynomially in the formula, over locations named by its variables plus boundedly many fresh ones, because the formula cannot distinguish heaps beyond counting cells up to its size. A polynomial-space algorithm enumerates such heaps and splittings recursively. Hardness reduces from quantified Boolean formulas, and undecidability with quantifiers reduces from finite validity of first-order logic, encoding relations by heap cells.

Key unstated prerequisites needed before this node is ready for formalization:

- Small model property for quantifier-free separation logic with magic wand
- Encoding of finite first-order structures into heaps for the undecidability of quantified separation logic

## Depends on

- [Frame rule](../separation-logic/frame.md)

## Proof depends on

- [Trakhtenbrot's theorem on finite satisfiability](../../../TheoryOfComputation/descriptive-complexity/finite-model-theory/trakhtenbrot-finite-validity.md)

## Sources

- C. Calcagno, H. Yang and P. W. O'Hearn, "Computability and complexity results for a spatial assertion language for data structures", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2001)*, Lecture Notes in Computer Science 2245, Springer (2001), 108–119, [doi:10.1007/3-540-45294-X_10](https://doi.org/10.1007/3-540-45294-X_10) (main theorems).
