# Discrete-time reachability and null-controllability over a field

For `n` state
coordinates and `m` input coordinates over any field, let `R N` be the matrix of the first `N`
blocks `A ^ j * B`. At `N = 0` it has column span `⊥` and rank zero. From `x` the trajectory at
step `N` is `A ^ N *ᵥ x` plus either the convolution sum or `R N` times the reversed first `N`
inputs. The endpoints from zero are exactly the column span of `R N`. All pairs of states can be
steered in exactly `N` steps iff `R N` has rank `n`. Any right inverse `S` supplies such a control:
reverse the blocks of `S *ᵥ (z - A ^ N *ᵥ x)` and take the input to be zero after that prefix.
The column span of `R N` equals that of `R n` for `N ≥ n`; thus all pairs can be steered in some
number of steps iff `R n` has rank `n`. Finally, every state can be steered to zero in exactly
`N` steps iff the column span of `A ^ N` is contained in that of `R N`. Neither `n` nor `m` is
required to be positive.

See Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
Section 3.2, Theorem 2 and equations (3.1)–(3.2), pp. 88–89, and Exercise 3.3.14(2), p. 99.
