# Convexity and concavity of the effective reproduction number in the vaccination strategy

**Setting.** In a population with $N$ groups, let $K \ge 0$ be the $N \times N$ next-generation matrix. A **vaccination strategy** is $\eta \in \Delta = [0,1]^N$, where $\eta_i$ is the fraction of group $i$ left unvaccinated (all-or-nothing vaccine). The **effective reproduction number** is the spectral radius

$$R_e(\eta) = \rho\big(K\,\mathrm{Diag}(\eta)\big) = \rho\big(\mathrm{Diag}(\eta)\,K\big).$$

Basic properties: $R_e(0) = 0$, $R_e(\mathbf{1}) = R_0$, $R_e$ is non-decreasing and positively homogeneous, $R_e(\lambda\eta) = \lambda R_e(\eta)$ for $\lambda \in [0,1]$. A matrix is **diagonally symmetrizable** if $d_iK_{ij} = d_jK_{ji}$ for some positive $d_1,\dots,d_N$ (equivalently $\mathrm{Diag}(d)K$ is symmetric); then its spectrum is real.

**Theorem.** Let $K \ge 0$ be diagonally symmetrizable with eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_N$ (so $\lambda_1 = R_0$, by Perron-Frobenius theory).

1. If $\lambda_N \ge 0$ (all eigenvalues non-negative), then $R_e$ is convex on $[0,1]^N$.
2. If $R_0$ is a simple eigenvalue of $K$ and every other eigenvalue is non-positive, then $R_e$ is concave on $[0,1]^N$.

This is the finite-dimensional case of the [convexity and concavity of $R_e$ for compact operators](convexity-and-concavity-of-the-effective-reproduction-number-for-compact-operators.md); see also [spectrum-preserving transformations of $R_e$](spectrum-preserving-transformations-of-re.md).

## Remarks

The source's claims beyond the statement above. "(ii) If $\lambda_2 \le 0$, then the function $R_e$ is concave" (arXiv:2211.11862, Theorem 1.1): item 2 above implies $\lambda_2 \le 0$, but not conversely, so this is a strictly weaker hypothesis (it also covers $K = 0$ with $N \ge 2$, where $\lambda_2 = 0 \le 0$ but $R_0 = \lambda_1 = 0$ is not a simple eigenvalue); not stated here.

## Expansion

If $\mathrm{Diag}(d)K = S$ is symmetric, then $\mathrm{Diag}(\eta)K$ has the same characteristic polynomial as the symmetric matrix $\mathrm{Diag}(\sqrt{\eta/d})\,S\,\mathrm{Diag}(\sqrt{\eta/d})$, by $\det(I - AB) = \det(I - BA)$, so $R_e(\eta)$ is its largest eigenvalue. When $S$ is positive semidefinite, the Courant–Fischer–Weyl min-max principle gives $R_e(\eta)$ as a supremum of functions linear in $\eta$, hence convex, as in the proof of the compact-operator theorem's convex case. When $S$ has exactly one positive eigenvalue, the matrix analogue of that theorem's concave case applies: along a segment of strictly positive strategies, the top eigenvalue of $\mathrm{Diag}(\eta)K$ stays simple and depends analytically on the segment's parameter, and its second derivative is nonpositive, giving concavity. Convexity or concavity of $R_e$ is what decides the shape of optimal vaccine allocations under a dose budget, the question that motivates the result.

## Sources

- Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022), Theorem 4.1 (stated in the introduction as Theorem 1.1), Proposition 2.3, <https://doi.org/10.48550/arXiv.2211.11862>. Published version: Journal of the European Mathematical Society 27 (2024) 3249–3274, <https://doi.org/10.4171/jems/1431>.
