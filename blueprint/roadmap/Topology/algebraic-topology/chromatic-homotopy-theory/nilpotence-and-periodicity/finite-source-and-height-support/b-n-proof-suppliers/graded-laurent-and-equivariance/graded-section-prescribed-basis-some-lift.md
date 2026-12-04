# A prescribed homogeneous K(n) basis has some homogeneous B(n) basis lift

Assume M is finite graded free over R and its natural scalar extension to S is identified with K(n)_*F. Every prescribed HOMOGENEOUS S-basis beta_j admits SOME homogeneous R-basis b_j mapping to it. This does not say that every chosen set of lifts is a basis.

## Proof sketch

Choose a homogeneous R-basis e_i of degrees d_i with basis image in S. If beta_j has degree d_prime_j, its invertible transition matrix satisfies A_ij in $S_{d_prime_j-d_i}$, and its inverse has (A_inverse)_ji in $S_{d_i-d_prime_j}$. The ring section S to R keeps v_n and degrees. Lift both finite matrix identities through it and set b_j=sum_i section(A_ij)e_i. This is a homogeneous basis with the prescribed image, even when the integer degree lists differ.

## Depends on

- [Stable B(n)-to-K(n) comparison data](../stable-model-and-finite-homology/stable-b-to-k-comparison-datum.md)

## Proof depends on

- [Finite B(n) homology admits a homogeneous free basis](all-height-b-homology-homogeneous-free.md)

## Sources

- D.C.Johnson and W.S.Wilson, BP Operations and Morava’s Extraordinary K-Theories, Math.Z.144 (1975), 55–75 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/jw-morava.pdf), The valid existence claim of Theorem 3.1; not the literal every-lift clause 3.5(c).
- A.Krishna and C.Ravi, Equivariant vector bundles, their derived category and K-theory on affine schemes, Ann.K-Theory 2 (2017), 235–275, DOI 10.2140/akt.2017.2.235 — [source edition](https://msp.org/akt/2017/2-2/akt-v2-n2-p04-p.pdf), The homogeneous free-basis source above; matrix-section argument is explicitly derived.
