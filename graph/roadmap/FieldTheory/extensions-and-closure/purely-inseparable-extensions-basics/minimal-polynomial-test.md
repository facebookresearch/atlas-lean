# Pure inseparability tested by the shape of every minimal polynomial

Let $L/F$ be an extension of fields and $q$ the exponential characteristic of $F$ ($1$ in characteristic zero, otherwise the prime characteristic). Then $L/F$ is purely inseparable if and only if for every $x\in L$ its minimal polynomial over $F$ is

$$
X^{q^n}-a\qquad\text{for some }n\ge0\text{ and }a\in F.
$$

For an element transcendental over $F$ the minimal-polynomial convention here gives the zero polynomial. There is no assumption that $L/F$ is finite or algebraic.

## Sources

- Keith Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Theorem B.3 and its proof, p. 14, for a finite extension in positive characteristic. Its printed part (2) uses a positive exponent index and a nonzero coefficient; the pinned criterion also covers base-field elements (index zero), including zero. See Corollary A.5 and proof, p. 11, for the one-root case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L297 "isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C").
