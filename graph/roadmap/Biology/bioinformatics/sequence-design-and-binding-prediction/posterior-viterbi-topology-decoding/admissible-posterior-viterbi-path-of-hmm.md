# Decoding the label marginals always obeys the model's grammar

Let $g$ be a hidden
Markov model on the states $0, \dots, n - 1$ with nonnegative weights in a linearly ordered
semifield, and let the likelihood of $x_0, \dots, x_T$ be nonzero. Then the posterior-Viterbi
path of length $T + 1$ for the label marginals $\pi_i(a)$ of $g$, under the grammar of the
nonzero initial and transition weights of $g$, is admissible for that grammar.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the second stage enforces the grammar defined by the state transition matrix).
