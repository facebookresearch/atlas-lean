# Normalized log-rank statistic and score

For a binary mutation matrix $M$, censoring
indicators $c$ and a gene set $S$, the normalized log-rank statistic is the score divided by the
censoring factor: $V(x^S, c) / \sigma(x^S, c) = w(S) / f(c)$. Since $f(c)$ does not depend on
$S$, maximizing the normalized statistic over gene sets maximizes $w$ when $f(c) > 0$.
