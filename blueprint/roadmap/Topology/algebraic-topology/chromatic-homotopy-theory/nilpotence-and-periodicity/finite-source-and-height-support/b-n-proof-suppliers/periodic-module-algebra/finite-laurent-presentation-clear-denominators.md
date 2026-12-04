# A finite Laurent presentation descends before localization

Let $T=\mathbb F_p[v_n,v_{n+1},\ldots,v_N]$ and $R_N=T[v_n^{-1}]$. Every finitely presented R_N-module M_N has the form $R_N\otimes_T M_T$ for a finitely presented T-module M_T.

## Proof sketch

Write a finite matrix presenting M_N. Multiply each column, or the entire matrix, by a sufficiently large v_n-power to clear all denominators. That column transformation is invertible after localization, so the localized cokernel is unchanged. Take the cokernel of the cleared finite T-matrix. This avoids applying the finite-generation-only Hilbert theorem to an R_N-module viewed as a possibly non-finitely-generated T-module.

## Depends on

- [A finite B(n)-coefficient presentation descends to finitely many variables](finite-matrix-presentation-descent-b-infty.md)

## Proof depends on

## Sources

- C.A.Weibel, The K-book, GSM 145, AMS 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), I Definition 3.7.1, localization of resolutions; explicit finite-presentation denominator clearing is given here.
