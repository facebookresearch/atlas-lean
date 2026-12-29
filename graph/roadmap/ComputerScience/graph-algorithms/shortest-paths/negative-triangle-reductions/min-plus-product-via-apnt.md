# The (min,+) product by simultaneous binary search over APNT

Let $A$ be an $I \times K$ and $B$ a $K \times J$ matrix, with $K$ finite, with entries in $\{-W, \dots, W\} \cup \{+\infty\}$. The $(\min,+)$ product $(A \star B)_{ij} = \min_k (A_{ik} + B_{kj})$ can be computed with $\lceil \log_2(4W + 2) \rceil$ calls to an APNT procedure (which returns, for a matrix $C$, the set of pairs $(i,j)$ with $A_{ik} + B_{kj} + C_{ij} < 0$ for some $k$) (each entry is one of the $4W + 2$ values in $\{-2W, \dots, 2W\} \cup \{+\infty\}$): maintain for each pair $(i,j)$ an interval known to contain $(A \star B)_{ij}$, and in each round set $C_{ij}$ to minus the midpoint of its interval; the APNT answer for $(i,j)$ tells whether $(A \star B)_{ij}$ is below the midpoint.

## Proof sketch

$(i,j)$ lies on a negative triangle with $C_{ij} = -c$ exactly when $\min_k(A_{ik} + B_{kj}) < c$. Every round halves every interval, and all pairs are searched in parallel by one APNT call.

## Sources

- V. Vassilevska Williams and R. Williams, "Subcubic Equivalences Between Path, Matrix, and Triangle Problems", Journal of the ACM 65(5), 2018.
