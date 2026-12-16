# Decoding coincides with position-wise decoding when that is admissible

Let the label
weights $\pi$ be nonnegative. If the position-wise decoded label sequence of length $T + 1$
obeys the grammar $G$ under $\ell$, has positive weight at every position, and its label is
the only one of largest weight at every position, then the posterior-Viterbi path carries
exactly the position-wise decoded labels.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
