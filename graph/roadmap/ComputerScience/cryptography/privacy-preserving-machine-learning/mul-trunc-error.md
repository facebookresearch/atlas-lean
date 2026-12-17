# Fixed-point ring encoding: truncating a product

Let
$\tilde x, \tilde y \in \mathbb{Q}_{\langle k,f\rangle}$. Then $\tilde x = \bar a \cdot 2^{-f}$ and
$\tilde y = \bar b \cdot 2^{-f}$ with $\bar a, \bar b \in \mathbb{Z}_{\langle k\rangle}$, and
$\tilde x \tilde y = \bar a \bar b \cdot 2^{-2f}$, of resolution $2^{-2f}$. With
$\bar d = \lfloor \bar a \bar b / 2^f \rfloor$ (rounding down, the integer division
`a * b / 2 ^ f`), $0 \le \tilde x \tilde y - \bar d \cdot 2^{-f} < 2^{-f}$; with
$\bar d = \lceil \bar a \bar b / 2^f - 1/2 \rceil$ (rounding to the nearest integer with ties
down), $-2^{-f}/2 < \tilde x \tilde y - \bar d \cdot 2^{-f} \le 2^{-f}/2$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §3.3 (resolution $2^{-2f}$ and error $\delta_t \cdot 2^{-f}$), with the bounds on $\delta_t$ from §3.1.
