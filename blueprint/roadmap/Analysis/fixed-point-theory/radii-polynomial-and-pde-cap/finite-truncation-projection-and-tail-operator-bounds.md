# Finite-truncation projection and tail operator bounds for PDE operators

Decomposing an infinite-dimensional PDE zero-finding map $F = L + \mathcal{N}$ into an $N$-mode Galerkin block and an exactly diagonal high-frequency tail reduces the infinite-dimensional defect $\|I - A \, DF(\bar{a})\|$ to a finite matrix norm plus an explicit tail bound $Z_1$.

**Theorem.** Let $X$ be a solid (lattice) Banach sequence space (meaning $|b_k| \le |c_k|$ for all $k$ implies $\|b\|_X \le \|c\|_X$, such as $\ell^1_\nu$) equipped with complementary bounded projections $\Pi_N$ onto the first $N$ modes ($0 \le k < N$) and $\Pi_\infty := I - \Pi_N$ onto the tail ($k \ge N$), with $\|\Pi_N\|_{\mathcal{B}(X)}, \|\Pi_\infty\|_{\mathcal{B}(X)} \le 1$. Let $F(a) = L a + \mathcal{N}(a)$ map $X$ into a codomain sequence space $Y$, where the tail rows of $L$ are strictly diagonal in the sense that $\Pi_\infty L = L_\infty \Pi_\infty$ with $(L_\infty a)_k = \lambda_k a_k$ ($k \ge N$) satisfying $\Lambda_N := \inf_{k \ge N} |\lambda_k| > 0$, so that $L_\infty^{-1} \Pi_\infty \in \mathcal{B}(X)$ obeys $\|L_\infty^{-1} \Pi_\infty\|_{\mathcal{B}(X)} \le \Lambda_N^{-1}$.

Given a finite-dimensional approximate zero $\bar{a} = \Pi_N \bar{a}$ and an invertible $N \times N$ approximate Jacobian inverse $A_N$ for $\Pi_N DF(\bar{a}) \Pi_N$, define the **block-diagonal approximate inverse**

$$
A := A_N \Pi_N + L_\infty^{-1} \Pi_\infty,
$$

assuming $A \, DF(\bar{a}) \in \mathcal{B}(X)$. Then:

1. **Exact block splitting of the linearized defect:** On $X$,

$$
I_X - A \, DF(\bar{a}) = B_0 + B_1,
$$

where $B_0 := \Pi_N \left( I_N - A_N \, \Pi_N DF(\bar{a}) \Pi_N \right) \Pi_N$ is a finite $N \times N$ matrix and the infinite-dimensional coupling-and-tail operator is

$$
B_1 := -A_N \Pi_N DF(\bar{a}) \Pi_\infty - L_\infty^{-1} \Pi_\infty D\mathcal{N}(\bar{a})
$$

(note that retaining $DF(\bar{a}) = L + D\mathcal{N}(\bar{a})$ in the first term accounts for any finite-row-to-tail coupling $\Pi_N L \Pi_\infty$, such as boundary conditions or tridiagonal couplings).

2. **Explicit $Z_0 + Z_1$ decomposition:** Setting $Z_0 := \|B_0\|_{\mathcal{B}(X)}$ and letting $Z_1 \ge \|B_1\|_{\mathcal{B}(X)}$ be any explicit upper bound (for example, $Z_1 := \|A_N \Pi_N DF(\bar{a}) \Pi_\infty\|_{\mathcal{B}(X)} + \|L_\infty^{-1} \Pi_\infty D\mathcal{N}(\bar{a})\|_{\mathcal{B}(X)}$), one obtains the rigorous defect bound

$$
\|I_X - A \, DF(\bar{a})\|_{\mathcal{B}(X)} \le Z_0 + Z_1.
$$

## Remarks

In spectral Galerkin discretizations of elliptic and parabolic PDEs where $\Lambda_N \to \infty$ as $N \to \infty$ and $\Pi_N DF(\bar{a}) \Pi_\infty$ decays geometrically in $N$, the tail bound $Z_1$ typically shrinks with $N$, allowing $Z_0 + Z_1 < 1$ to be certified at moderate truncation order (Day, Lessard, and Mischaikow 2007, Sections 2–3; Lessard and Reinhardt 2014, Section 3).

## Depends on

- [Newton-like fixed-point operator and radii polynomial](newton-like-operator-and-radii-polynomial.md)
- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)

## Proof depends on

- [Newton-like fixed-point operator and radii polynomial](newton-like-operator-and-radii-polynomial.md)
- [Weighted Chebyshev Banach algebra l^1_nu](weighted-chebyshev-banach-algebra-l1-nu.md)

## Sources

- S. Day, J.-P. Lessard, and K. Mischaikow, *Validated continuation for equilibria of PDEs*, SIAM J. Numer. Anal. 45(4) (2007), 1398–1424, Sections 2–3, [DOI:10.1137/050645968](https://doi.org/10.1137/050645968).
- J.-P. Lessard and C. Reinhardt, *Rigorous numerics for nonlinear differential equations using Chebyshev series*, SIAM J. Numer. Anal. 52(1) (2014), 1–22, Section 3, [DOI:10.1137/13090883x](https://doi.org/10.1137/13090883x).
