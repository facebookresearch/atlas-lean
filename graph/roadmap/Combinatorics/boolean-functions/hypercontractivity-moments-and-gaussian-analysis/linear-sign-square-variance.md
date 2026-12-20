# Squaring a weighted sum of fair signs gives a sharp variance formula

For $L=\sum_i a_i x_i$ let $V=\sum_i a_i^2$. The fourth moment is
$3V^2-2\sum_i a_i^4$, so the variance of $L^2$ is $2(V^2-\sum_i a_i^4)$.
In positive dimension $n$ this is at most $2(1-1/n)V^2$, with equality precisely when
each $a_i^2$ equals $V/n$. Zero weights and the identically zero score are allowed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 1.20, p. 37, which asks for the variance of the square of a homogeneous first-level score. The fourth-moment identity, the sharp variance bound at fixed coefficient energy and dimension, and its equality criterion are proved here.
