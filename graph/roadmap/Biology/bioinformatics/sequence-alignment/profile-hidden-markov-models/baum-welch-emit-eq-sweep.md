# Baum-Welch emission updates from forward sweeps alone

For a hidden Markov model with a
finite set of states, a finite alphabet and weights in a semifield, a finite family of training
sequences (the sequence $X$ having length `len X` and letters `seq X`), a state $i$ and a
letter $y$, the updated emission weight $E^{\mathrm{new}}_{i}(y)$ is computed from the
terminations of the emission-count sweeps: with $(P_{X}, e_{X}(y'))$ the termination of the
sweep for $i, y'$ over $X$, it equals

$$\Bigl(\sum_X e_X(y)/P_X\Bigr) \Big/ \sum_{y'} \sum_X e_X(y')/P_X.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Eq. (2) with Theorem 2 and the remark after it that the $E$ emission parameters can be calculated independently.
