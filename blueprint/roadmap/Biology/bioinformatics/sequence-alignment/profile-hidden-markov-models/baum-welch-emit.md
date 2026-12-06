# Baum-Welch update of an emission weight

For a hidden Markov model with a finite set of
states, a finite alphabet and weights in a semifield, a finite family of training sequences, the
sequence $X$ having length `len X` and letters `seq X 1, …, seq X (len X)`, a state $i$ and a letter
$y$, the updated emission weight is

$$E^{\mathrm{new}}_{i}(y) = \frac{\sum_{X} e_{i}(y, X)/P(X)}
  {\sum_{y'} \sum_{X} e_{i}(y', X)/P(X)},$$

with Lean's convention $a / 0 = 0$ for a vanishing $P(X)$ or denominator.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", Eq. (2).
