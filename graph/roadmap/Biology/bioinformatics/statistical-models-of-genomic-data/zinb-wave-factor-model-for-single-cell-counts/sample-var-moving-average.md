# Sample Var moving Average

Let `s = t − h`, `h = ⌊(w − 1)/2⌋ ≤ t`, `0 < w` and `s + w ≤ n`. In a finite panel, assume
that each gene at ranks `[s, s + w)` has variance `1` and each distinct pair has covariance `0`,
using uniform weights `1 / card ι`. Then the population variance (divisor `card ι`) of the
per-sample window mean `(∑_{j < w} zᵣ(s + j)) / w` is `1 / w`.
