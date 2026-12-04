# Finite B(n) homology admits a homogeneous free basis

For every finite p-local spectrum F, $B(n)_*F$ is finite free as a GRADED R-module: it has a finite homogeneous R-basis. Under the stable natural base change, the images are a homogeneous S-basis of $K(n)_*F$.

## Proof sketch

Descend its finite homogeneous idempotent matrix to A_N. Encode homological grading by Gm over Fp acting with weights |v_j|. The base Fp is a PID; apply the final equivariant Laurent extension theorem. The extending Fp-Gm-module is finite-dimensional and decomposes into finitely many weight spaces, whose field bases give a homogeneous A_N-basis. Extend to R and apply natural lambda base change. No ordinary ungraded free basis is silently homogenized.

## Depends on

- [Stable B(n)-to-K(n) comparison data](../stable-model-and-finite-homology/stable-b-to-k-comparison-datum.md)

## Proof depends on

- [Finite retracts preserve B(n) projectivity and natural base change](../stable-model-and-finite-homology/finite-retract-b-projectivity-and-base-change.md)
- [A finite graded projective descends by a homogeneous idempotent matrix](homogeneous-finite-idempotent-laurent-descent.md)
- [Character grading and diagonalizable equivariant modules agree](character-graded-modules-equivariant.md)
- [Diagonalizable equivariant projectivity equals underlying projectivity](equivariant-projectivity-underlying-diagonalizable.md)
- [Diagonalizable Laurent projectives over a PID are equivariantly extended](pid-laurent-equivariant-projectives-extended.md)

## Sources

- A.Krishna and C.Ravi, Equivariant vector bundles, their derived category and K-theory on affine schemes, Ann.K-Theory 2 (2017), 235–275, DOI 10.2140/akt.2017.2.235 — [source edition](https://msp.org/akt/2017/2-2/akt-v2-n2-p04-p.pdf), Def 3.3, Prop 3.12, Lemma 4.3 and Theorem 8.1(2); exact all-height application in the independently audited homogeneous-basis proof.
- D.C.Johnson and W.S.Wilson, BP Operations and Morava’s Extraordinary K-Theories, Math.Z.144 (1975), 55–75 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/jw-morava.pdf), Theorem 3.1 graded freeness statement p64, with this corrected separate source proof.
