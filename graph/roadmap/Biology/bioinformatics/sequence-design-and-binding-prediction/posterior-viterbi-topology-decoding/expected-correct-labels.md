# Posterior expected number of correctly labelled positions

For a label sequence
$y = (y_0, \dots, y_T)$, the sum over all state paths $w$ of $\Pr(w \mid x)$ times the number
of positions $t \le T$ with $\ell(w_t) = y_t$, where $\Pr(w \mid x)$ is the joint weight over
the likelihood.

## Sources

- Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the optimal accuracy decoding it compares with).
