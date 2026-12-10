# Fixed-point ring encoding: the truncation error

For every integer $\bar x$ and every
$f$, let $\delta_t = \bar x / 2^f - \mathrm{trunc}(\bar x, f)$. Rounding down,
$\mathrm{trunc}(\bar x, f) = \lfloor \bar x / 2^f \rfloor$ (the integer division `x / 2 ^ f`),
gives $0 \le \delta_t < 1$; rounding to the nearest integer with ties down,
$\mathrm{trunc}(\bar x, f) = \lceil \bar x / 2^f - 1/2 \rceil$, gives $-1/2 < \delta_t \le 1/2$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.1, for both bounds; it says "rounds to the nearest integer", and its bound $-0.5 < \delta_t \le 0.5$ is what makes ties go down.
