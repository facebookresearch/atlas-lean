# An uninterrupted run of thresholded weighted-majority prediction

For $n>0$ experts, start at the supplied nonnegative real weights. At each binary round take
the heavier vote, choosing true in a tie. Count disagreement with the outcome as one mistake,
then apply thresholded halving. The outputs are the mistake count and the final weight vector.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 18.4, p. 331, specifies a run from unit weights and asks for a bound on mistakes over intervals. This recursion from an arbitrary initial vector is defined here.
