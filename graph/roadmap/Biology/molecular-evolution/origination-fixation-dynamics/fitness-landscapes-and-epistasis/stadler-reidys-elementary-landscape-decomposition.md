# Stadler–Reidys elementary landscape graph-Laplacian decomposition

This node covers P. F. Stadler's (1996) and C. M. Reidys and P. F. Stadler's (2002) spectral theory of combinatory fitness landscapes on regular sequence graphs. Let $G = (V, E)$ be a finite $D$-regular connected graph of genotypes (such as the Hamming graph $Q_\kappa^n$ of sequences of length $n$ over an alphabet of size $\kappa$) with graph Laplacian $\Delta = D I - A$. A fitness function $f : V \to \mathbb{R}$ is called an *elementary landscape* if it satisfies Grover's wave equation

$$
\Delta f = \lambda\,(f - \bar{f}),
$$

i.e., $f - \bar{f}$ is an eigenfunction of $\Delta$ with eigenvalue $\lambda$. Let $0 < \lambda_1 < \lambda_2 < \dots$ be the distinct nonzero eigenvalues of $\Delta$, and let $f_p$ be the orthogonal projection of $f$ onto the eigenspace of $\lambda_p$, its $p$-th elementary component. On the Hamming graph $Q_\kappa^n$ the nonzero eigenvalues are $\lambda_p = \kappa p$ for $p = 1, \dots, n$, with multiplicities $\binom{n}{p}(\kappa - 1)^p$, and $f_p$ collects the interaction terms of order $p$ of the Walsh–Krawtchouk expansion. Stadler and Reidys proved that every fitness landscape $f$ on a connected regular sequence graph (such as a Cayley or distance-regular graph) decomposes orthogonally into elementary components $f = \bar{f} + \sum_p f_p$ (generalizing the Walsh–Hadamard / Krawtchouk expansion), that a nonconstant landscape is elementary with eigenvalue $\lambda$ if and only if its random-walk autocorrelation function is a pure exponential $\rho(s) = (1 - \lambda / D)^s$, and that the amplitude spectrum $B_p = \|f_p\|^2 / \|f - \bar{f}\|^2$ determines the random-walk autocorrelation through $\rho(s) = \sum_p B_p (1 - \lambda_p / D)^s$.

## Depends on

- [Walsh coefficients of a combinatorially complete landscape](walsh-decomposition-of-fitness-landscapes/walsh-coefficients-of-a-combinatorially-complete-landscape.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of combinatory fitness landscapes on $D$-regular graphs, the graph Laplacian $\Delta$, and Grover's elementary-landscape condition $\Delta(f - \bar{f}) = \lambda(f - \bar{f})$.
2. Orthogonal spectral decomposition of $L^2(V)$ into Laplacian eigenspaces (specifically Krawtchouk/Walsh modes on Hamming graphs $Q_\kappa^n$).
3. Proof that a landscape has purely exponential random-walk autocorrelation $\rho(s) = (1 - \lambda/D)^s$ if and only if it is elementary, and reconstruction of $\rho(s)$ from the amplitude spectrum $B_p$.

## Sources

- P. F. Stadler, "Landscapes and their correlation functions", *Journal of Mathematical Chemistry* 20 (1996), 1–45.
- C. M. Reidys and P. F. Stadler, "Combinatorial landscapes", *SIAM Review* 44 (2002), 3–54.
