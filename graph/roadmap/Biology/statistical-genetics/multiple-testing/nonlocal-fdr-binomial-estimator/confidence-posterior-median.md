# Confidence-posterior median estimate of the nonlocal false discovery rate

For a number
$N$ of features, a real $C$, the probability $\Pi_0$ that a statistic lies in the rejection
region under its null hypothesis, and the number $x$ of statistics in the region, the estimate is

$$\tilde\Phi_C(x) = \min\bigl(\Pi_0 / S_C^{-1}(1/2; x),\ 1\bigr),$$

read as $1$ when $S_C^{-1}(1/2; x) = 0$, where $S_C^{-1}$ is the inverse binomial significance
function (`binomialSignificanceInv`).

## Sources

- introduced here, for the confidence-posterior median $\tilde\Phi_C$ of D. R. Bickel, *Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2, equation (8), which writes $\tilde\Phi$ for $\tilde\Phi_1$.
