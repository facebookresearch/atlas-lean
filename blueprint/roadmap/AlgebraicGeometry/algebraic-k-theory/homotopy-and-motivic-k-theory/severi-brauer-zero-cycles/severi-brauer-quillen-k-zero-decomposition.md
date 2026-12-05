# Quillen K0 of a Severi–Brauer variety

Let $D$ be central simple of degree $r$ over a field $F$, $X=\operatorname{SB}(D)$ its left-ideal variety, and $J$ its tautological left $D$-bundle. The functors $P\mapsto P\otimes_{D^{\otimes i}}J^{\otimes i}$ on finite projective right modules, for $0\le i<r$, induce an isomorphism $\bigoplus_{i=0}^{r-1} K_0(D^{\otimes i})\xrightarrow{\sim}K_0(X)$, with tensor products over $F$.

## Proof sketch

Define regular bundles by Mumford regularity after a splitting field. The resolution has terms $T_i\otimes_{D^{\otimes i}}J^{\otimes i}$; after splitting it is Quillen’s projective-space resolution, hence descends as an exact resolution. Resolution and additivity give the decomposition and its base-change naturality.

## Depends on

- [The Severi–Brauer variety of a central simple algebra](severi-brauer-variety.md)
- [The Severi–Brauer tautological bundle](severi-brauer-tautological-bundle.md)

## Proof depends on

- [Quillen resolution for exact categories](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/quillen-resolution-theorem.md)

## Sources

- Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in Mathematics 145 (2013) — [author-hosted edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), V § 1.6, Theorem 1.6.2, Definition 1.6.4 and resolution (1.6.5); using right projective modules and the left action on the ideal bundle.
