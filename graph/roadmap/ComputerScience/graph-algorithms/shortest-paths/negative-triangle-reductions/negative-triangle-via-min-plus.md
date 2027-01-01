# Negative triangle detection with one (min,+) product

Let $I$, $J$ and $K$ be finite sets. A tripartite graph $(A, B, C)$ on parts $I$, $J$ and $K$, with integer edge weights and $+\infty$ for no edge, has a negative triangle, a triple $(i, j, k)$ with $A_{ik} + B_{kj} + C_{ij} < 0$, if and only if $\min_{i,j}\big((A \star B)_{ij} + C_{ij}\big) < 0$, where $(A \star B)_{ij} = \min_{k} (A_{ik} + B_{kj})$ and a minimum over no values is $+\infty$.

## Sources

- V. Vassilevska Williams and R. Williams, "Subcubic Equivalences Between Path, Matrix, and Triangle Problems", Journal of the ACM 65(5), 2018.
