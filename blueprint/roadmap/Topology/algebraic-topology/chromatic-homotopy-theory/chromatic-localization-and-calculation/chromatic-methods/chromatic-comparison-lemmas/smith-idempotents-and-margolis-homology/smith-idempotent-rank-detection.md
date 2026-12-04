# The Smith idempotent detects vector-space rank

For a finite vector space V over a field of characteristic p, e_m(V^⊗k) is nonzero
exactly when dim V≥m.

## Proof sketch

When dim V≥m, label the rows by distinct basis vectors and reverse each column. The
coefficient of that labeling under the symmetrizer is a unit mod p. When dim V<m, a
basis labeling repeats a vector at least p times in the top row, so its row stabilizer
forces every coefficient to be divisible by p.

## Depends on

- [The p-local Young idempotent used by Smith](smith-young-idempotent.md)

## Proof depends on

- [Smith hook lengths are p-local units](smith-young-hook-unit.md)

## Sources

- D. C. Ravenel, Nilpotence and Periodicity in Stable Homotopy Theory, Annals of Mathematics Studies 128, Princeton University Press, 1992 — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Theorem C.1.5 and its proof, pp. 194–195.
