# Adjoint extension from nonnegative to all real levels

Let $T,T^*:H_\infty\to H_\infty$ be a formal-adjoint pair. Assume each has order at most $m$ in the existing nonnegative convention: $H^{s+m}\to H^s$ whenever $s\ge0$ and $s+m\ge0$. Then $T$ and $T^*$ have full-scale order at most $m$. Their bounds are locally uniform as the real level varies over a compact interval.

## Proof sketch

The positive-positive levels are assumed. Pivot duality turns the corresponding positive estimate for $T^*$ into every negative-negative estimate for $T$. When the input and output straddle zero, interpolate between the two endpoint estimates with one level zero. Reverse the roles for $T^*$. Uniqueness on the common core gives compatible extensions; interpolation between outer level endpoints supplies local uniformity. No absent negative level is used before it has been constructed.

## Depends on

- [Analytic order on all real spectral levels](full-spectral-analytic-order.md)
- [Analytic order on the smooth Hilbert scale](../../../../operator-algebras/operator-k-theory/noncommutative-geometry-and-k-theory/spectral-triples/local-index-formulas/differential-calculus/analytic-operator-order.md)

## Proof depends on

- [Pivot duality of opposite spectral levels](spectral-scale-pivot-duality.md)
- [Interpolation between full spectral levels](spectral-scale-interpolation.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition 4.15 with footnote 8 and Lemma 4.7, pp.94,96; involutive selected-calculus hypotheses.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer, 1976 — [source edition](https://link.springer.com/book/10.1007/978-3-642-66451-9), Weighted-L2 interpolation, Theorem 5.5.3, p.120.
