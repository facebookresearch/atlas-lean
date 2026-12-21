# Revealed variance per observed symbol is nondecreasing for symmetric product scores

Draw $N$ independent symbols from the same finite nonempty alphabet with law $p$. Let
$g_k$ denote the score after averaging all but $k$ revealed symbols. Each kernel is invariant under
permuting its arguments and averaging the first symbol of $g_{k+1}$ gives $g_k$. Thus the
same kernels describe all reveal orders.
For $1\le s\le t\le N$, $\operatorname{Var}(g_s)/s\le\operatorname{Var}(g_t)/t$ under the
respective product laws. Only kernels through order $N$ enter the assertion.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 8.22, p. 237, which asks for monotonicity of revealed variance divided by the number of observed coordinates for a symmetric function on an iid finite product. The conditional scores are represented here by their successively marginalized kernels and the proof uses the finite Efron–Stein inequality.
