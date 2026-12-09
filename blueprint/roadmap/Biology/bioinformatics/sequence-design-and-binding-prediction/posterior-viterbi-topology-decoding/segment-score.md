# Per-segment score

For label weights $\pi_i(a)$ and a segment $(p, k, a)$, the segment
score is the arithmetic mean $\frac{1}{k} \sum_{j < k} \pi_{p + j}(a)$ of the weights of the
segment's label over the segment.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the arithmetic mean of the first stage posterior probabilities within the segment for the Viterbi-assigned label).
