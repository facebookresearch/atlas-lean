# Order of an element of a group

Let $x$ be an element of a group (or monoid) $G$. The *order* $o(x)$ of $x$ is the least integer $n \ge 1$ with $x^n = 1$ if such an integer exists; otherwise $x$ has *infinite order* and $o(x)$ is defined to be $0$.

**Properties (not part of the linked definition).** Thus $o(x) = 1$ exactly when $x = 1$, and for every natural number $i$ (every integer $i$ when $G$ is a group), $x^i = 1$ if and only if $o(x)$ divides $i$ ([powers equal to the identity](../element-order-divides-exponent.md)).

## Sources

- At the Mathlib revision below, the consequences in the last sentence are `orderOf_eq_one_iff`, `orderOf_dvd_iff_pow_eq_one` and `orderOf_dvd_iff_zpow_eq_one` in `Mathlib.GroupTheory.OrderOfElement`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, pp. 8 to 9.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`orderOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L179 "orderOf"), in `Mathlib.GroupTheory.OrderOfElement`.
