# Influence of any leaf in recursive odd majority

Let $r,h$ be natural numbers. Give all leaves of the complete $(2r+1)$-ary tree of depth $h$
independent fair Boolean signs. Every internal sign is the strict majority of its children.
For each fixed leaf, the probability that negating just its sign changes the root equals
$\bigl(\binom{2r}{r}/2^{2r}\bigr)^h$. The probability is the fraction of all full sign assignments
that change the outcome. The result includes a unary tree and depth zero, in both cases giving
influence one. It is not an expected number of turns.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of 13 December 2016, Exercise 9.2, p. 177, asks for the influence of a specified leaf of a complete $b$-ary majority tree with $b=2r+1$. The binomial formula, its range and its base cases are proved here.
