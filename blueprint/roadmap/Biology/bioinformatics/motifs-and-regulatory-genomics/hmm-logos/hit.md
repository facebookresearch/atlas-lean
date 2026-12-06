# Hitting weight of a profile HMM state

The sum `∑'` of the weights `walkProb` of the
walks that visit the state of type `s` at node `i` after the begin state. The begin state is not
counted as a visit, so the value for the begin state `(M, 0)` is `0`; and, as `∑'` is, the sum is
`0` when the family of weights is not summable.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Definition 1.
