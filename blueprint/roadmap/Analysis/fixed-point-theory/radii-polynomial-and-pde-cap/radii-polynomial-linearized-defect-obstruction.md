# Linearized defect Z_0 >= 1 obstructs radii-polynomial fixed-point enclosure

The contraction condition $p(r) = Y_0 + (Z_0 - 1)r + Z_2 r^2 < 0$ is impossible for every $r > 0$ whenever the linearized defect satisfies $Z_0 \ge 1$, making $Z_0 < 1$ a strictly necessary condition for any verified radii-polynomial CAP fixed-point enclosure.

**Lemma (Hypothesis-removal obstruction).** Let $Y_0 \ge 0$, $Z_0 \ge 0$, and $Z_2 \ge 0$, and let $p(r) = Y_0 + (Z_0 - 1)r + Z_2 r^2$ be the radii polynomial.

1. **Impossibility for $Z_0 \ge 1$:** If $Z_0 \ge 1$, then for every $r > 0$,

$$
p(r) = Y_0 + (Z_0 - 1) r + Z_2 r^2 \ge Y_0 \ge 0,
$$

so no radius $r_0 > 0$ satisfies $p(r_0) < 0$. Moreover, the upper bound on the derivative norm satisfies $\kappa(r) := Z_0 + Z_2 r \ge 1$ for all $r > 0$, so neither self-mapping nor Banach contraction of $T(x) = x - A F(x)$ can be certified by the radii polynomial theorem. (Equivalently, $Z_0 < 1$ suffices to guarantee invertibility of $A \, DF(\bar{x}) = I_X - (I_X - A \, DF(\bar{x}))$ via Neumann series.)
2. **Sharpness contrast witness:** Fix $Y_0 = \frac{1}{100}$ and $Z_2 = 2$.
   - When $Z_0 = \frac{1}{5} < 1$, the discriminant is $(1 - Z_0)^2 - 4 Y_0 Z_2 = \frac{16}{25} - \frac{2}{25} = \frac{14}{25} > 0$, and $r_0 = \frac{1}{10}$ satisfies $p(\frac{1}{10}) = \frac{1}{100} - \frac{4}{50} + \frac{2}{100} = -\frac{1}{20} < 0$ with contraction factor $\kappa = Z_0 + Z_2 r_0 = \frac{2}{5} < 1$, certifying a unique fixed point in $\overline{B_{1/10}(\bar{x})}$.
   - Removing $Z_0 < 1$ by setting $Z_0 = 1$ gives $p(r) = \frac{1}{100} + 2 r^2 \ge \frac{1}{100} > 0$ for every $r > 0$, completely obstructing the CAP fixed-point enclosure.

## Depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)

## Proof depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)

## Sources

- S. Day, J.-P. Lessard, and K. Mischaikow, *Validated continuation for equilibria of PDEs*, SIAM J. Numer. Anal. 45(4) (2007), 1398–1424, Section 2, [DOI:10.1137/050645968](https://doi.org/10.1137/050645968).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
