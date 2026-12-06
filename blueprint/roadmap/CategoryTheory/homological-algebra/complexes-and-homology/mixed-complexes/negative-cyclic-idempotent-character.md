# The negative cyclic idempotent cycle

For an idempotent $e$ in an associative unital characteristic-zero algebra, define
\[
\operatorname{ch}^-(e)=e+\sum_{m\ge1}d_m(2e-1)[e|\cdots|e]u^m,
\qquad d_m=(-1)^m\prod_{j=m}^{2m-1}j.
\]
There are $2m$ bracketed $e$ slots in the $m$-th term. This is a closed degree-zero
cycle in the normalized negative cyclic complex. The coefficients are integers, so
the expression is defined without dividing in the algebra.

## Proof sketch

In normalized chains, $b((2e-1)[e]^{2m})=[e]^{2m-1}$ and
$B((2e-1)[e]^{2m})=2(2m+1)[e]^{2m+1}$. Also $B(e)=[e]$.
The identities $d_1=-1$ and $d_m=-2(2m-1)d_{m-1}$ for $m\ge2$ cancel $b$ against
$uB$ in every degree. The product completion of the negative cyclic complex contains
the resulting infinite series.

## Depends on

- [Negative cyclic complexes](negative-cyclic-complex.md)
- [Connes' operator on normalized chains](connes-chain-b-operator.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [checked edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §3, idempotent relations and cyclic pairing, pp. 229–230; the displayed normalized negative-cyclic cycle is deduced directly from the b/B identities above.
- Charles Weibel, The Hodge filtration and cyclic homology, K-Theory 12 (1997), 145–164 — [checked edition](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/hodge+hc.pdf), §2 negative totalization, p.5; displayed chain-cycle identity is the explicit algebraic deduction.
