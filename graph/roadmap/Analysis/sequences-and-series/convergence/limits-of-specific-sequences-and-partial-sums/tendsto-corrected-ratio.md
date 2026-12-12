# Fractional-part correction

Let $0 < a < b < 1$, $c, d > 0$ and $\mu \in \mathbb{R}$, put $s = \log a / \log b$, and let
$f, g : \mathbb{N} \to \mathbb{R}$ satisfy $f(n) \sim c\, n^{-\mu} a^{-n}$ and
$g(m) \sim d\, m^{-\mu} b^{-m}$. Then
$\frac{f(n)}{g(\lfloor s n \rfloor)}\, b^{\,s n - \lfloor s n \rfloor} \to \frac{c}{d}\, s^{\mu}$
as $n \to \infty$. No convergence of the fractional parts is required.

## Sources

- E. Y. Jin and C. M. Reidys, *Irreducibility in RNA structures*, arXiv:0902.3784 (2009), Proposition 1 and equation (7.4) in its proof, with the leading constants and the fractional-part factor restored.
