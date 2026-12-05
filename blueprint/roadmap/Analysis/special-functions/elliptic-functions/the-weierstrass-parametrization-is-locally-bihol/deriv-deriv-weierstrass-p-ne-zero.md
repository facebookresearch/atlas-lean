# $\wp''$ does not vanish at the half periods

For a period pair $L$ with lattice $\Lambda$
and $z \notin \Lambda$ with $2z \in \Lambda$, $\wp''(z) \ne 0$.

The proof: $\wp'(z) = 0$, so $(\wp(z), 0)$ lies on the curve $y^2 = 4x^3 - g_2x - g_3$, and
`PeriodPair.curve_nonsingular` gives $12\wp(z)^2 - g_2 \ne 0$, that is,
$\wp''(z) = 6\wp(z)^2 - g_2/2 \ne 0$.
