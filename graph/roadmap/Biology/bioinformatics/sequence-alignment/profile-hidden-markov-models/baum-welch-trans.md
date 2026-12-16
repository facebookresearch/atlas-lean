# Baum-Welch update of a transition weight

For a hidden Markov model with a finite set of
states and weights in a semifield, a finite family of training sequences, the sequence $X$ having
length `len X` and letters `seq X 1, …, seq X (len X)`, and states $i, j$, the updated transition
weight is

$$T^{\mathrm{new}}_{i,j} = \frac{\sum_{X} t_{i,j}(X)/P(X)}
  {\sum_{j'} \sum_{X} t_{i,j'}(X)/P(X)},$$

with Lean's convention $a / 0 = 0$ for a vanishing $P(X)$ or denominator.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", Eq. (1).
