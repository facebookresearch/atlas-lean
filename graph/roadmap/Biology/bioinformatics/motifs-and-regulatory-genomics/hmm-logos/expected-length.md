# Weighted length of the sequences a profile HMM emits

The sum `∑'` over walks of the number
of visits the walk makes to match and insert states (each visit emits one letter) times the
weight `walkProb` of the walk, which is `0` when that family is not summable.

## Sources

- Schuster-Böckler, Schultz and Rahmann (2004), Proposition 3 (the expected number of emitted letters).
