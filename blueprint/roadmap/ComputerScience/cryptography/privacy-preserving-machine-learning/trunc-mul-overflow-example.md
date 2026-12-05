# Fixed-point ring encoding: a truncated product can overflow

For $k = 4$ and $f = 1$,
$7 \in \mathbb{Z}_{\langle 4\rangle}$, and truncating $7 \cdot 7 = 49$ by one bit gives $24$
both when rounding down, $\lfloor 49 / 2 \rfloor$ (the integer division `7 * 7 / 2 ^ 1`), and
when rounding to the nearest integer with ties down, $\lceil 49 / 2 - 1/2 \rceil$, but
$24 \notin \mathbb{Z}_{\langle 4\rangle}$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.3, which notes that the output overflows once $\bar a \bar b$ reaches $k + f$ bits; the instance is not theirs.
