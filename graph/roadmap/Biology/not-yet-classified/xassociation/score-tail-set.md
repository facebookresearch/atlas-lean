# Score Tail Set

The upper tail set of a quadratic genetic score at response $y$ for fixed null fit $b₀$.
For the last $p$ entries $u(z)$ of the log-likelihood gradient at $b₀$, take all responses $z$
with $u(z)^T K u(z) ≥ u(y)^T K u(y)$. A matrix $K=ww^T$ gives a squared burden score and
diagonal weights a SKAT-type sum of squares. The gradient is zero if undefined.
