# A margin certificate from approximate Chow parameters

On the uniform $n$-bit cube, let $p$ be a real polynomial of Fourier degree at most $k$,
let $f$ be its sign (positive at zero), and let $g$ be any sign-valued prediction table.
The score-weighted distance $2\mathbb E[|p|\,1_{f\ne g}]$ equals the sum over sets of size
at most $k$ of $\widehat p(S)(\widehat f(S)-\widehat g(S))$, where hats denote uniform
parity correlations. If every such correlation differs by at most $\eta\ge0$, then for
every $t>0$ the disagreement probability is at most the probability of $|p|\lt t$ plus
$\eta\sum_S|\widehat p(S)|/(2t)$. No assumptions on the degree of $g$ are needed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorems 5.1 and 5.8, pp. 114 and 116, state exact uniqueness from Chow parameters. Equation (5.20), p. 129, uses score-weighted disagreement for a linear form. The finite error certificate for approximate low-degree parameters of the supplied separator is proved here.
