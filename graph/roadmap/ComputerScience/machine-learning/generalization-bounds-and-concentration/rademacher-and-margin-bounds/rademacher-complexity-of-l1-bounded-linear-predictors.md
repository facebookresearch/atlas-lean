# Rademacher complexity of l1-bounded linear predictors

Let $n \ge 1$, $\phi : Z \to \mathbb{R}^n$ be a feature map, $B \ge 0$, and let $F = \{z \mapsto \langle w, \phi(z)\rangle : \sum_{j} |w_j| \le B\}$. If a sample $S = (z_1, \dots, z_m)$, $m \ge 1$, satisfies $|\phi(z_i)_j| \le R$ for all $i$ and $j$, then

$$
\hat{R}_S(F) \le B R \sqrt{\frac{2\ln(2n)}{m}}.
$$

## Expansion

Statement prerequisites:

- [Empirical Rademacher complexity](../rademacher-complexity/rademacher-complexity.md)
- [Massart's finite-class lemma](../rademacher-complexity/rademacher-complexity-le-of-finite.md)
- [Rademacher average of a ball of linear predictors](../rademacher-average-linear-ball-le.md)

Proof prerequisites:

- [Massart's finite-class lemma](../rademacher-complexity/rademacher-complexity-le-of-finite.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014.
