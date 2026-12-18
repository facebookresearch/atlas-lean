# Baum-Welch transition updates from forward sweeps alone

For a hidden Markov model with
a finite set of states and weights in a semifield, a finite family of training sequences (the
sequence $X$ having length `len X` and letters `seq X`) and states $i, j$, the updated
transition weight $T^{\mathrm{new}}_{i,j}$ is computed from the terminations of the
transition-count sweeps: with $(P_{X}, t_{X}(j'))$ the termination of the sweep for $i, j'$
over $X$, it equals

$$\Bigl(\sum_X t_X(j)/P_X\Bigr) \Big/ \sum_{j'} \sum_X t_X(j')/P_X.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Eq. (1) with Theorem 1 and the remark after Theorem 2 that the $T$ transition parameters can be calculated independently.
