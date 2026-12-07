# Steady Source poisson Law

For a positive constant count rate `rate`, Bateman's equations have a unique solution on
nonnegative times: `W n t = (rate * t) ^ n / n! * exp (-rate * t)`. The functions are continuous at
zero; derivatives are required only at positive times. The recursive construction uses
`relaxation`, with the zero-count case identified by `amount_bolus`.

1. The constructed family solves the equations, and every solution agrees with it on `[0, ∞)`.
2. At each nonnegative time the total mass is one, and the mean and second centered moment
   both equal `rate * t`; all three series converge.
3. At positive mean `μ = rate * t`, adjacent masses have ratio `μ / n`. A noninteger mean has
   the unique mode `⌊μ⌋`; a positive integer mean `m` has exactly the two equal modes `m - 1`
   and `m`, strictly above all other masses.
4. For `K` independent, measurable natural-valued counts with this Poisson law on a probability
   space, the expected number equal to `n` is `K * (rate * t) ^ n / n! * exp (-rate * t)`.
   Measurability and the probability-space condition make the expectation precise.

The model assumes constant source activity and a detector that loses no counts. The historical
scintillation measurements are observations outside these conclusions.

## Sources

- E. Rutherford, H. Geiger and H. Bateman, "The probability variations in the distribution of α particles", including H. Bateman's appended note "On the probability distribution of α particles", Philosophical Magazine, Series 6, 20 (1910), 698–707, especially pp. 704–707. https://doi.org/10.1080/14786441008636955
