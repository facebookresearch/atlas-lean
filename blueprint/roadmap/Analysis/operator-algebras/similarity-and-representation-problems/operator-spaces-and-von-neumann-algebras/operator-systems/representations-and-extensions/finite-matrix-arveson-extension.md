# Arveson extension into a finite matrix algebra

For S⊂A an operator system with the same unit as the unital complex C*-algebra A and a
CP map phi:S→M_n(C), there is a CP extension psi:A→M_n(C) agreeing at the unit and with
the same norm.

## Proof sketch

Convert phi to its positive functional on M_n(S). Extend that functional positively to
M_n(A), preserving all of its values on M_n(S), using the order-unit extension theorem.
Convert back to a CP matrix map; in particular its value at 1 matches phi(1). The CP
unit-norm formula proves the norm equality.

## Depends on

- [Concrete operator system](../../../../completely-positive-maps/concrete-operator-system.md)
- [Completely positive map between operator systems](../../../../completely-positive-maps/completely-positive-map.md)
- [C*-algebra, not necessarily with an identity element](../../../../cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Proof depends on

- [Positive matrix functionals and finite-target CP maps](../matrix-order-and-positive-maps/positive-matrix-functional-cp-correspondence.md)
- [Extension of a positive order-unit functional](positive-functional-extension.md)
- [The norm of a CP map on an operator system](../matrix-order-and-positive-maps/cp-map-unit-norm.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.11 and finite-dimensional extension before Theorem II.6.9.12.
- Vern I. Paulsen and Mark Tomforde, Vector spaces with an order unit, Indiana University Mathematics Journal 58 (2009), 1319–1360, DOI 10.1512/iumj.2009.58.3518; arXiv:0712.2613v4 — [checked edition](https://arxiv.org/pdf/0712.2613v4), Corollary 2.15 and Proposition 3.10.
