# Counting complex polynomial roots with Pellet’s test and Graeffe iteration

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. How many of its roots lie in a given open disk? Translate the center to zero and scale the radius to one. If one coefficient dominates all the others combined, its index gives the count, including multiplicities. Graeffe iteration can separate the roots inside the unit circle from those outside it before the comparison is made.

## The disk and the coefficient comparison

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [The strict coefficient test on a disk](coefficient-test.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [A successful Pellet test counts roots with multiplicity](pellet-count.md)
- [A separated root cluster passes the unaccelerated test](unaccelerated-separation.md)

## Squaring the roots

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)

## Counting after iteration

- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)
- [A successful Graeffe test counts roots in the original disk](graeffe-count.md)
- [Fixed separation factors guarantee success after Graeffe iteration](constant-separation.md)

## Related results

- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)
- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)
- [Positive roots counted with multiplicity are bounded by coefficient sign variation](https://github.com/facebookresearch/atlas-lean/blob/efdb7e458edf03565a2382871aef4b2be3a3833e/graph/roadmap/Algebra/zeros-of-polynomials/descartes-rule-of-signs/positive-root-count.md)
- [The signed remainder sequence of two polynomials](https://github.com/facebookresearch/atlas-lean/blob/2654d0c663cfd54bc6dd50f23c09a9066514fa81/graph/roadmap/Algebra/zeros-of-polynomials/sturm-s-theorem/two-input-signed-remainders.md)

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A simple near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v3), arXiv:1509.06231v3 (published version: J. Symbolic Comput. 86, 51–96); equation (1), p. 4, §2, pp. 9–10, and §§3.1–3.2, pp. 11–14 (Definitions 1–2, Theorems 1 and 3, Corollary 1, Lemma 3 and Algorithms 1–2).
