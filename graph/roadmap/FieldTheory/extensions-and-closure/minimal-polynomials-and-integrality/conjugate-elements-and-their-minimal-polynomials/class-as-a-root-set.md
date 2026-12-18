# The roots in an algebraic extension are the elements of the conjugate class

Let $L/K$ be an algebraic field extension and let $c$ be a class of elements of $L$ with the same minimal polynomial $m_c\in K[X]$. Its carrier is the set of all $x\in L$ in that class. The set of roots of $m_c$ **in $L$** equals the carrier of $c$. Each root occurs once as a set element, even if it has multiplicity greater than one. Neither normality nor separability is assumed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for equality of the roots and the conjugates inside a finite Galois extension. The pinned set equality applies to an algebraic extension without either the splitting or separability assumption.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ConjRootClass.rootSet_minpoly_eq_carrier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean#L167 "ConjRootClass.rootSet_minpoly_eq_carrier").
