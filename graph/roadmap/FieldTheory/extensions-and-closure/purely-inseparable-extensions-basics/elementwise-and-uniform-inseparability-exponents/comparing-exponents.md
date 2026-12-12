# A uniform exponent bounds every element exponent

Let $L/K$ be a purely inseparable field extension that has a uniform exponent. Write $q=p$ in characteristic $p>0$ and $q=1$ in characteristic zero. Denote by $E$ the least $n\ge0$ such that $b^{q^n}$ lies in the image of $K$ for **all** $b\in L$. For an individual element $a$, denote by $e(a)$ the least $n\ge0$ for which $a^{q^n}$ lies in that image. Then

$$e(a)\le E\qquad\text{for every }a\in L.$$

Indeed, the exponent that works for every element is one of the admissible exponents for $a$. No finite-dimensionality assumption is needed when a uniform exponent is given.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPurelyInseparable.elemExponent_le_exponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Exponent.lean#L208 "IsPurelyInseparable.elemExponent_le_exponent").
