# Output probabilities at any valid time bound

Let $M$ be a uniform probabilistic
polynomial-time machine, and let $T$ be any worst-case running-time bound for $M$, not necessarily
a polynomial. On every input $x$, the probability of a word $y$ under the output distribution of
$M$ is the probability, under the law of the random tape, that the output after $T(|x|)$
transitions is $y$. A halted configuration stays fixed, so every valid bound gives the same
probability.

## Sources

- derived here.
