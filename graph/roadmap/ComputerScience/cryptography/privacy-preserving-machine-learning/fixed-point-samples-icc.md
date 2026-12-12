# Fixed-point ring encoding: the fixed-point type samples an interval

For $k > 0$ and
every $f$, let $e = k - f$ (an integer exponent). Then $\mathbb{Q}_{\langle k,f\rangle}$ is the set
of rationals of the form $m \cdot 2^{-f}$ with $m \in \mathbb{Z}$ that lie in
$[-2^{e-1} + 2^{-f}, 2^{e-1} - 2^{-f}]$, and both ends of this interval are in
$\mathbb{Q}_{\langle k,f\rangle}$.

## Sources

- Catrina and Saxena, *Secure Computation with Fixed-Point Numbers*, §2.2, which describes $\mathbb{Q}_{\langle k,f\rangle}$ this way for $k > 0$ and $f \le k$.
