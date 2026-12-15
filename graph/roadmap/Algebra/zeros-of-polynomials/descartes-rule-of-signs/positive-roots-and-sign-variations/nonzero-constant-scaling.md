# Left multiplication by a nonzero constant preserves sign variation

Let $R$ be a linearly ordered ring with identity and a strict ring order, so addition preserves strict inequalities and multiplication on either side by a positive element preserves them. The ring need not be commutative. For $a\in R$ with $a\ne0$ and any $P\in R[X]$, let $C(a)$ be the constant polynomial with value $a$. Then

$$V(C(a)P)=V(P),$$

where $V$ counts adjacent changes of sign in the coefficients after zeros are removed. The hypothesis is on the scalar, not on the polynomial.

## Sources

- R. D. Arthan, [*Descartes’ Rule of Signs by an Easy Induction*](https://arxiv.org/pdf/0710.1881v2), arXiv:0710.1881v2 (14 October 2007), p. 2, the simultaneous change of signs: this treats the scalar $-1$ for real coefficients only. The general nonzero-scalar statement is the pinned Mathlib theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.signVariations_C_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L123 "Polynomial.signVariations_C_mul").
