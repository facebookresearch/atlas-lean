# The quantity $P$ of Gaudron and Rémond

For a natural number $g$ and real numbers $D$
and $M$,

$$P(g, D, M) = 4 (9g)^{4g} (8g)^{64 g^2} D \max\Bigl(M + \tfrac32 g,
\log\bigl(4 (9g)^{4g} D\bigr)\Bigr)^2.$$

For an abelian variety of dimension $g$ over a number field $k$, with $D = [k : \mathbb{Q}]$ and
$M$ the maximum of $1$ and of the Faltings heights of the abelian varieties in play, this is the
quantity $P$ of É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014),
2057–2108, p. 2098, <https://doi.org/10.1215/00127094-2782528>. The definition uses Mathlib's
`Real.log`, so it is total: $\log 0 = 0$ and $\log(-x) = \log x$; this matters only outside that
setting, where $D \ge 1$.
