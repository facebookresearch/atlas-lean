# IICR of a stationary population with heterogeneous effective size along the genome

**Model.** Consider a stationary panmictic population in which a fraction $a_i > 0$ of the genome ($\sum_{i=1}^K a_i = 1$) evolves with
constant relative effective size $\lambda_i > 0$, $i = 1, \dots, K$ (for example through linked selection), with time measured in units of
$2N$ generations for a reference number $N$ of diploid individuals. Writing $\mu_i = 1/\lambda_i$, the pairwise coalescence time in class $i$
has the [finite pairwise coalescence-time law](../../site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/is-pair-time-law.md) with constant relative size $\lambda_i$, the exponential law of rate
$\mu_i$, so the pairwise coalescence time at a random genomic position is a mixture of exponentials:

$$R(t) = \Pr(T_2 \ge t) = \sum_{i=1}^K a_i e^{-\mu_i t} \qquad (t \ge 0).$$

**Proposition.** The [IICR](iicr-of-a-pairwise-coalescence-time.md) of $T_2$, computed with the density on nonnegative times $f(t) = \sum_{i=1}^K a_i \mu_i e^{-\mu_i t}$ (the source's Equation 1), is

$$\mathrm{IICR}(t) = \frac{\sum_{i=1}^K a_i e^{-\mu_i t}}{\sum_{i=1}^K a_i \mu_i e^{-\mu_i t}} \qquad (t \ge 0),$$

and, whenever at least two distinct $\lambda_i$ have positive weight, it has the following shape:

1. $\mathrm{IICR}$ is strictly increasing on $[0, \infty)$ (backward in time);
2. $\mathrm{IICR}(0) = \bigl(\sum_i a_i/\lambda_i\bigr)^{-1}$, the $a$-weighted harmonic mean of the $\lambda_i$;
3. $\lim_{t\to\infty} \mathrm{IICR}(t) = \max_i \lambda_i$, regardless of the weight of the largest class.

## Sources

- S. Boitard, A. Arredondo, L. Chikhi, and O. Mazet, "Heterogeneity in effective size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications for demographic inference under linked selection", Genetics (2022), <https://doi.org/10.1093/genetics/iyac008> (PMC8893248).
