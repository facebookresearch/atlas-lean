# Decoded labels are position-wise maximizers when these are admissible

Let the label
weights $\pi$ be nonnegative. If the position-wise decoded label sequence of length $T + 1$
obeys the grammar $G$ under $\ell$ and has positive weight at every position, then at every
position $i \le T$ the label of the posterior-Viterbi path has the largest weight
$\max_b \pi_i(b)$.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding".
