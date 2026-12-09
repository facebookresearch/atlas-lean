# Finite path counting

The fair simple random walk starts at zero and has independent measurable increments,
each taking values `±1` almost surely with probability `1/2` for either sign.
Its running maximum and first passage time are `runningMaximum` and `firstPassageTime`.
Every event determined by the positions through time `n` has probability equal to the
number of its admissible paths divided by `2ⁿ`; in particular each individual admissible
path has probability `2⁻ⁿ`. This includes the unique empty path when `n = 0`.

Measurability is stated explicitly, and increments are indexed from zero rather than one.
Null exceptional outcomes are permitted by `hSteps`.

## Sources

- Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, [The Simple Random Walk](https://www.randomservices.org/random/bernoulli/Walk.html), section *The Maximum Position*; William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
