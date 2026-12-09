# Reduction of Bordellès (2015) Theorem 1 to El Marraki's Mertens bounds

Let
$M(t) = \sum_{1 \le n \le \lfloor t \rfloor} \mu(n)$ (`mertensSum`). Assuming
$|M(t)| \le 0.10917\, t / \log t$ for all $t \ge 685$ and
$|M(t)| \le 362.7\, t / (\log t)^2$ for all $t > 1$, we have:
1. $|\sum_{1 \le n \le \lfloor x \rfloor} \mu(n) / n| < 0.19 / \log x$ for all $x \ge 33$, and
2. $|\sum_{1 \le n \le \lfloor x \rfloor} \mu(n) / n| < 546 / (\log x)^2$ for all $x > 1$.

This avoids MacLeod's linear bound by combining `abs_moebiusDivSum_le_of_mertensSum`,
`integral_div_log_rpow_le`, the small-range bounds on $(1, 6000]$, and the exact integral
$\int_1^{685} |M(t)|\,dt = 2232$.

## Sources

- Olivier Bordellès, *Some Explicit Estimates for the Möbius Function*, J. Integer Seq. 18 (2015), Article 15.11.1, Theorem 1.
