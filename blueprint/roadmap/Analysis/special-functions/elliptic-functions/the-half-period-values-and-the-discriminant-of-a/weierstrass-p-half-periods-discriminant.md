# The half-period values and the discriminant of a period lattice

Let $L$ be a period
pair with periods $\omega_1, \omega_2$, invariants $g_2, g_3$ and Weierstrass function $\wp$, and
let $e_1 = \wp(\omega_1/2)$, $e_2 = \wp(\omega_2/2)$ and $e_3 = \wp((\omega_1 + \omega_2)/2)$.
Then $e_1, e_2, e_3$ are pairwise distinct,
$4X^3 - g_2X - g_3 = 4(X - e_1)(X - e_2)(X - e_3)$ in $\mathbb{C}[X]$, and
$g_2^3 - 27g_3^2 = 16\bigl((e_1 - e_2)(e_1 - e_3)(e_2 - e_3)\bigr)^2 \ne 0$.

This bundles `PeriodPair.weierstrassP_half_periods_ne`, `PeriodPair.cubic_eq_mul_half_periods`,
`PeriodPair.g₂_cube_sub_g₃_sq_eq` and `PeriodPair.discriminant_ne_zero`.

## Sources

- J. S. Milne, *Elliptic Curves*, 2nd ed., author's version, Chapter III, §3, Lemma 3.6, p. 95, and the proof of Theorem 3.10, p. 96; the identity with the factor $16$ is DLMF, equation 23.3.4.
