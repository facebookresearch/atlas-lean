# Asymptotic freeness of Haar-unitary matrices and spectral sums

Independent Haar-distributed $N \times N$ unitary matrices are asymptotically free from deterministic matrices with bounded norms, so the empirical eigenvalue law of $A_N + U_N B_N U_N^*$ converges almost surely to $\mu_A \boxplus \mu_B$.

For each $N \ge 1$, let $U_N^{(1)}, \dots, U_N^{(m)}$ be independent Haar-distributed random matrices in the unitary group $U(N)$, and let $A_N, B_N$ be deterministic $N \times N$ Hermitian matrices with uniformly bounded operator norms.

1. If $(A_N, B_N)$ converges jointly in $*$-distribution under $\operatorname{tr}_N$, then the families $\{U_N^{(1)}, (U_N^{(1)})^*\}, \dots, \{U_N^{(m)}, (U_N^{(m)})^*\}$ and $\{A_N, B_N\}$ are almost surely asymptotically free as $N \to \infty$, with each $U_N^{(k)}$ converging in $*$-distribution to a Haar unitary ($\varphi(u^n) = \delta_{n,0}$).

2. Under the weaker hypothesis that the individual empirical spectral measures of $A_N$ and $B_N$ converge weakly to compactly supported probability measures $\mu_A$ and $\mu_B$, $\{A_N\}$ and $\{U_N^{(1)} B_N (U_N^{(1)})^*\}$ are almost surely asymptotically free; in particular, the empirical spectral distribution of $A_N + U_N^{(1)} B_N (U_N^{(1)})^*$ converges almost surely weakly to the free additive convolution $\mu_A \boxplus \mu_B$ (and for positive $A_N, B_N$, the spectrum of $A_N^{1/2} U_N^{(1)} B_N (U_N^{(1)})^* A_N^{1/2}$ converges to $\mu_A \boxtimes \mu_B$).

## Depends on

- [Free independence](../is-freely-independent.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)
- [Free multiplicative convolution and Voiculescu's $S$-transform](free-multiplicative-convolution-and-s-transform.md)

## Proof depends on

- [Free independence](../is-freely-independent.md)
- [Free cumulants of a moment sequence](../free-cumulant.md)
- [Voiculescu's asymptotic freeness of independent GUE matrices](voiculescu-asymptotic-freeness-independent-gue.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)
- [Free multiplicative convolution and Voiculescu's $S$-transform](free-multiplicative-convolution-and-s-transform.md)

## Expansion

Decompose Haar-unitary asymptotic freeness into three self-contained steps following Mingo–Speicher Chapter 4:
1. **Weingarten calculus on $U(N)$:** express expectations of polynomial entries of $U_N$ and $U_N^*$ via sums over pairs of permutations weighted by the unitary Weingarten function $\operatorname{Wg}(N, \sigma)$, and derive its leading $N$-asymptotics via the Möbius function on noncrossing partitions.
2. **Expectation convergence to free cumulants:** compute $\mathbb{E}[\operatorname{tr}_N(P(U_N, U_N^*, D_N))]$ and show that only noncrossing permutations contribute at order $O(1)$.
3. **Variance / Gromov–Milman concentration on $U(N)$:** establish $O(N^{-2})$ variance decay for normalized traces to upgrade convergence in expectation to almost-sure convergence.

## Sources

- D. Voiculescu, *A strengthened asymptotic freeness result for random matrices with applications to free entropy*, Internat. Math. Res. Notices (1998), 41–63, [DOI](https://doi.org/10.1155/S107379289800004X).
- B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. (2003), 953–982, [DOI](https://doi.org/10.1155/S107379280320917X).
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 4, Theorem 4.3.7 and Section 4.3.
