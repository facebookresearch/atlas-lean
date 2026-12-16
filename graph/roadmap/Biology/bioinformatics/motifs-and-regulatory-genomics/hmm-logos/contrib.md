# Weighted contribution of a profile HMM state

Each visit to a match or insert state emits
one letter, and a delete state emits none. The contribution of the state of type `s` at node `i` to
a walk is the number of letters it emits along the walk, and `contrib s i` is the sum `∑'` over
walks of the contribution times the weight `walkProb` of the walk, which is `0` when that family
is not summable.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Definition 2.
