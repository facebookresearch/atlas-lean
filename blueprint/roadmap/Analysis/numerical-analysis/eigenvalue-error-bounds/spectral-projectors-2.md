# Spectral projectors of a complex square matrix

Let `A` act by column multiplication.
Index the summands by the distinct roots of its characteristic polynomial. For an eigenvalue
`λ`, its maximal generalized eigenspace is the kernel of `(A - λ I)^l`, where `l` is the
size of the largest Jordan block at `λ`. These subspaces form an internal direct sum, and
`P λ` is the projector onto its summand along the sum of the other summands.

The projectors are the unique family of idempotents with these ranges, pairwise zero products
and sum the identity. In any Jordan basis, `P λ` becomes the diagonal mask for all the
columns in Jordan blocks at `λ`. At a simple eigenvalue one can normalize right and left
eigenvectors so that `w* u = 1`; then `P λ = u w*` for every such normalized pair. The
matrix `(A - λ I) P λ` is nilpotent of index `l`, the least positive exponent killing it.

## Sources

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, §1.8.2, equations (1.16)–(1.19) and the uniqueness remark after (1.18).
