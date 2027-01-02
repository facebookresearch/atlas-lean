# Calcagno–Yang–O'Hearn decidability of quantifier-free separation logic

Validity of quantifier-free separation logic formulas built from points-to atoms, separating conjunction and the magic wand is decidable and PSPACE-complete, while adding quantifiers over locations makes validity undecidable.

**Theorem (Calcagno, Yang and O'Hearn, 2001).** Consider the assertion language over stacks and finite heaps with atoms $\mathrm{emp}$, $x \mapsto (y, z)$ (or a fixed number $k \ge 1$ of fields), equalities $x = y$, Boolean connectives, separating conjunction $*$ and separating implication $-\!\!*$, interpreted over a countably infinite set of locations. Validity of quantifier-free formulas of this language is decidable and $\mathrm{PSPACE}$-complete, and so is satisfiability. If first-order quantifiers over locations are added, validity is not recursively enumerable, hence undecidable; for cells with a single field this is a later theorem of Brochenin, Demri and Lozes, and there the separating implication is needed.

## Expansion

The upper bound proves a small model property: a quantifier-free formula is valid iff it holds in all heaps of size bounded polynomially in the formula, over locations named by its variables plus boundedly many fresh ones, because the formula cannot distinguish heaps beyond counting cells up to its size. A polynomial-space algorithm enumerates such heaps and splittings recursively. Hardness reduces from quantified Boolean formulas. For cells with at least two fields, undecidability with quantifiers reduces from finite validity of first-order logic with one binary relation, each pair of the relation being stored in the fields of one heap cell. A cell with a single field cannot store a pair in this way. There Brochenin, Demri and Lozes translate weak second-order logic over one-field heaps into the quantified logic with separating implication, whereas without separating implication the quantified one-field logic is decidable. At least one field is required, because without fields a heap is just a finite set of locations, and the quantified logic translates into weak monadic second-order logic with equality as its only relation, which is decidable.

Key unstated prerequisites needed before this node is ready for formalization:

- Small model property for quantifier-free separation logic with magic wand
- Encoding of finite first-order structures into heaps with at least two fields for the undecidability of quantified separation logic
- Encoding of weak second-order logic into the quantified logic of one-field heaps with separating implication

## Depends on

- [Frame rule](../separation-logic/frame.md)

## Proof depends on

- [Trakhtenbrot's theorem on finite satisfiability](../../../../TheoryOfComputation/computational-complexity/descriptive-complexity/finite-model-theory/trakhtenbrot-finite-validity.md)

## Sources

- C. Calcagno, H. Yang and P. W. O'Hearn, "Computability and complexity results for a spatial assertion language for data structures", in *Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2001)*, Lecture Notes in Computer Science 2245, Springer (2001), 108–119, [doi:10.1007/3-540-45294-X_10](https://doi.org/10.1007/3-540-45294-X_10) (main theorems).
- R. Brochenin, S. Demri and É. Lozes, "On the almighty wand", in *Computer Science Logic (CSL 2008)*, Lecture Notes in Computer Science 5213, Springer (2008), 323–338, [doi:10.1007/978-3-540-87531-4_24](https://doi.org/10.1007/978-3-540-87531-4_24) (abstract and Section 1: for one field, equivalence with weak second-order logic, undecidability, and decidability without separating implication).
