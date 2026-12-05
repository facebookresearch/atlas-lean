# Scalar smash commutes with closed cell colimits

For a based CGWH $G$-space $A$, the functor $X\mapsto X\wedge A$ commutes with set-indexed componentwise wedges, pushouts along closed based inclusions, and unions of sequences of closed based inclusions. These colimits are taken in based CGWH $G$-spaces.

## Proof sketch

Use N=e and J=G in the closed-pushout and closed-union statements to obtain the indicated colimits of G-spaces. Each indicated colimit exists by the closed-pushout and closed-union constructions, with coproducts given by wedges. The equivariant smash–function correspondence identifies maps from the smash of a colimit into any based $G$-space $Z$ with compatible maps from its stages into $F(A,Z)$. The same compatibility describes maps from the colimit of the stage smashes into $Z$. Thus the canonical comparison has the universal property of an isomorphism. Closed inclusions remain closed after smashing, ensuring the sequential target colimit stays in the indicated class.

## Depends on

- [Based spaces with a compact-Lie action](../../point-set-universe-models/compact-lie-based-g-spaces.md)

## Proof depends on

- [The equivariant smash–function correspondence](equivariant-smash-function-correspondence.md)
- [Based smash preserves closed inclusions](based-smash-closed-inclusion.md)
- [Normal fixed points preserve closed pushouts](normal-fixed-closed-pushout.md)
- [Normal fixed points of a closed sequential union](normal-fixed-closed-sequential-union.md)

## Sources

- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5 §§1–2 pp. 39–41, closed diagonal, closed pushouts, closed sequential unions and exponential correspondence.
- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), II §1 pp. 26–27; III Lemma 1.6 p. 35, the closed colimits used for cells.
