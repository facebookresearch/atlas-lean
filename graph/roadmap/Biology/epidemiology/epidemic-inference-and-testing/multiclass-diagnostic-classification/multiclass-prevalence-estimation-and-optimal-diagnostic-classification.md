# Multiclass prevalence estimation and optimal diagnostic classification

**Setting.** A diagnostic assay returns a measurement $\mathbf r$ in a measurable space $X$ carrying a reference measure $\mu$. The tested population consists of $N \ge 1$ classes $1, \dots, N$ (for an antibody test: naive, previously infected, vaccinated, ...) with class-conditional densities $P_1, \dots, P_N$ with respect to $\mu$, that is, measurable functions $P_k \ge 0$ with $\int P_k \, d\mu = 1$, and with **generalized prevalences** $q = (q_1, \dots, q_N)$, $q_k \ge 0$, $\sum_k q_k = 1$. A random sample has measurement density $Q = \sum_k q_k P_k$ with respect to $\mu$, so its measurement has the probability law $Q\,\mu$.

**Prevalence estimation.** Fix a measurable bin label $b : X \to \{1, \dots, N\}$, with bins $D_j = \{\mathbf r : b(\mathbf r) = j\}$ (possibly empty), and let $P_{j,k} = \int_{D_j} P_k \, d\mu$ and $Q_j = \int_{D_j} Q \, d\mu = \sum_k P_{j,k} q_k$. Let $\mathbf A$ be the $(N-1) \times (N-1)$ matrix with entries $P_{j,k} - P_{j,N}$ ($j, k < N$) and $\overline{\mathbf P_N} = (P_{j,N})_{j<N}$. For $\mathbf m \in \mathbb R^{N-1}$ put $\mathbf v = \mathbf A^{-1}(\mathbf m - \overline{\mathbf P_N})$ and let $\operatorname{rec}(\mathbf m) \in \mathbb R^N$ have coordinates $v_1, \dots, v_{N-1}$ and $1 - \sum_{k<N} v_k$; it is not projected onto the simplex. If $\det \mathbf A \ne 0$, then:

1. $\operatorname{rec}(Q_1, \dots, Q_{N-1}) = q$;
2. for $S \ge 1$ independent samples $\mathbf r_1, \dots, \mathbf r_S$ with law $Q\,\mu$, the estimate $\hat q = \operatorname{rec}(\hat Q_1, \dots, \hat Q_{N-1})$, with the empirical fractions $\hat Q_j = S^{-1}\#\{i : b(\mathbf r_i) = j\}$, is unbiased, $\mathbb E[\hat q_k] = q_k$ for every $k$ and every $S \ge 1$, and $\mathbb E[(\hat q_k - q_k)^2] \to 0$ as $S \to \infty$ for every $k$, including $k = N$.

**Optimal classification.** For sets $D_1, \dots, D_N \subseteq X$, the prevalence-weighted total misclassification is

$$\mathscr L(D_1, \dots, D_N) = \sum_{j=1}^N q_j \int_{X \setminus D_j} P_j \, d\mu .$$

Call $(D_j)$ *admissible* if each $D_j$ is measurable and, for each class $l$, almost every measurement with respect to $P_l\,\mu$ lies in exactly one $D_j$. Let $c(\mathbf r)$ be the least $j$ that maximizes $q_j P_j(\mathbf r)$. Then $c$ is measurable, and:

3. for every admissible $(D_j)$, the cells $\{c = j\}$ have loss at most $\mathscr L(D_1, \dots, D_N)$, and so do the cells $\{a = j\}$ of every measurable $a : X \to \{1, \dots, N\}$ with $q_{a(\mathbf r)} P_{a(\mathbf r)}(\mathbf r) = \max_j q_j P_j(\mathbf r)$ for all $\mathbf r$;
4. if, for each class $l$, almost every measurement with respect to $P_l\,\mu$ has a unique maximizer of $q_j P_j$, the strict-winner cells $D_j^\star = \{\mathbf r : q_k P_k(\mathbf r) < q_j P_j(\mathbf r) \text{ for all } k \ne j\}$ have the same loss as the cells $\{c = j\}$.

## Sources

- R. A. Luke, A. J. Kearsley, P. N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic settings with more than two classes", *Mathematical Biosciences* 358 (2023), 108982, Section 3 (Eqs. for prevalence estimation and optimal domains) and the Lemma of Appendix A, <https://doi.org/10.1016/j.mbs.2023.108982> (preprint arXiv:2210.02366).
