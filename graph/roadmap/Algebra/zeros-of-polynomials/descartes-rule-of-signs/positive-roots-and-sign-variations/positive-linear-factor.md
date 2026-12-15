# A monic linear factor with positive root increases coefficient sign variation

Let $R$ be a unital ring with a strict linear ring order: addition preserves strict inequalities, as does multiplication on either side by positive elements. Let $a>0$ in $R$ and $0\ne P\in R[X]$. Writing $C(a)$ for the corresponding constant polynomial and $V$ for coefficient sign variation with zeros omitted, one has

$$V(P)+1\le V\bigl((X-C(a))P\bigr).$$

The linear factor is on the left. The assertion is a lower bound on the increase; it does not assert that the increase is exactly one.

## Sources

- R. D. Arthan, [*Descartes’ Rule of Signs by an Easy Induction*](https://arxiv.org/pdf/0710.1881v2), arXiv:0710.1881v2 (14 October 2007), p. 1, Lemma 2, for a positive real root and the factor $a-X$, including the case of one such factor. Its sign convention differs by an overall minus sign from $X-a$. The pinned inequality does not assume commutative multiplication.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.succ_signVariations_le_X_sub_C_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L264 "Polynomial.succ_signVariations_le_X_sub_C_mul").
