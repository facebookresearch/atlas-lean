# Summing Laplacian insertions in a zeta bracket

For either chosen parity of the residue datum, let $p\in\mathbb N$ and let $X_0,\ldots,X_p$ be an allowed tuple for its multiple zeta bracket. Then

$$\sum_{j=0}^{p}\langle X_0,\ldots,X_j,\Delta,X_{j+1},\ldots,X_p\rangle_z
=(z+p)\langle X_0,\ldots,X_p\rangle_z$$

as meromorphic functions. The trace uses the grading in even data and the ordinary identity weight in odd data.

## Proof sketch

Inside each resolvent term use $\Delta=\lambda-(\lambda-\Delta)$. The first part is $(z-1)$ times the corresponding identity insertion at argument $z-1$, by Euler's recurrence; the second is the original bracket, with its sign corrected by removing one slot. Sum over the $p+1$ positions and use unit insertion to obtain $(z-1)+(p+1)=z+p$. Work initially far enough to the right that the recurrence and all integrals are defined, then continue meromorphically. The argument uses trace linearity rather than a grading-specific sign.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-bracket.md)

## Proof depends on

- [Unit insertion in the multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-unit-insertion.md)
- [Recurrence of the gamma function](../../../../../../special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma 7.7 and its complete resolvent/recurrence computation, p.111; ordinary unit insertion in Lemma 5.1 equation (5.2), p.103.
