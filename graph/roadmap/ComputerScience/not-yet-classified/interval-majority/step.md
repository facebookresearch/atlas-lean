# Thresholded halving after binary expert advice

With $n>0$ experts, let $W$ be their total weight before the outcome is observed. Halve the
weight of each expert whose binary prediction was wrong and whose weight is at least $W/(4n)$;
leave all other weights unchanged. Eligibility for every update uses the same old total.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 18.4, p. 331, specifies the binary voting and update rules, starting from unit weights, and asks for an interval guarantee. The update function on weight vectors is defined here.
