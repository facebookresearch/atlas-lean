# Maximal bias is attained

On a finite set $V$, let $S$ be a probability distribution,
$T:V\to\mathbb R$ arbitrary real weights and $d:V\times V\to\mathbb R$ nonnegative.
A fair binary classifier assigns each $x\in V$ a probability distribution $M_x$ on $\{0,1\}$
such that the total variation distance between $M_x$ and $M_y$ is at most $d(x,y)$ for all
$x,y\in V$. Some such classifier attains the supremum of the signed gap
$\sum_{x\in V} S(x)M_x(0)-\sum_{x\in V} T(x)M_x(0)$ over all fair binary classifiers.

## Sources

- Dwork, Hardt, Pitassi, Reingold and Zemel, *Fairness Through Awareness* (ITCS 2012), [arXiv:1104.3913v2](https://arxiv.org/abs/1104.3913v2), Definition 3.2, equation (8). The authors take both $S$ and $T$ to be probability distributions. Attainment for arbitrary $T$ and nonnegative costs without a diameter bound is proved here.
