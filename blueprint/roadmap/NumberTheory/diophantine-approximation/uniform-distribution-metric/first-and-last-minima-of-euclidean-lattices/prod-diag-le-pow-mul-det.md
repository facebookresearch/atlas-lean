# Minkowski's fundamental inequality for reduced forms

**Minkowski's fundamental inequality for reduced forms**, with an explicit constant. Let `Y`
be a real positive definite `g × g` matrix, reduced in the sense of Minkowski
(`Matrix.IsMinkowskiReduced`). Then

$$Y_{0,0} Y_{1,1} \cdots Y_{g-1,g-1} \le g^g \, (9/4)^{(g-1)(g-2)/2} \det Y,$$

with a natural-number exponent `(g-1)(g-2)/2 = 0 + 0 + 1 + ⋯ + (g-2)`.

This is the product over `k` of `Y_{k,k} ≤ (9/4)^(k-1) λ_k`
(`Matrix.IsMinkowskiReduced.diag_le_of_isGreedyMinima`), with the weak form of Minkowski's second
theorem `λ₁ ⋯ λ_g ≤ g^g det Y` (`Matrix.IsGreedyMinima.prod_le_pow_mul_det`). The constant is
derived here.

## Sources

- E. S. Barnes, *Minkowski's fundamental inequality for reduced positive quadratic forms*, J. Austral. Math. Soc. Ser. A 26 (1978), 46–52, (1.1), p. 46 (the existence of a constant `λ_n` with `a₁₁ a₂₂ ⋯ a_nn ≤ λ_n D`, due to Minkowski).
