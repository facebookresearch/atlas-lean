# Multiparameter quantum Cramér–Rao bound and weak-commutativity compatibility

For a smooth $p$-parameter family $\rho_{\boldsymbol{\theta}}$ with SLD Fisher matrix $[F_Q]_{jk} = \frac{1}{2}\operatorname{Tr}(\rho_{\boldsymbol{\theta}}\{L_j, L_k\})$, every locally unbiased estimator obeys $\operatorname{Cov}(\hat{\boldsymbol{\theta}}) \succeq (M F_Q)^{-1}$; saturating this bound requires weak commutativity $\operatorname{Im}\operatorname{Tr}(\rho_{\boldsymbol{\theta}} L_j L_k) = 0$.

Let $\boldsymbol{\theta} = (\theta_1, \dots, \theta_p) \in U \subseteq \mathbb{R}^p$ ($p \ge 1$, open $U$) parameterize a $C^1$ family of density operators $\rho_{\boldsymbol{\theta}}$ on a positive finite-dimensional Hilbert space $\mathcal{H}$ with Hermitian SLD operators $L_1, \dots, L_p$ solving $\partial_{\theta_j} \rho_{\boldsymbol{\theta}} = \frac{1}{2}(\rho_{\boldsymbol{\theta}} L_j + L_j \rho_{\boldsymbol{\theta}})$. Define the real symmetric *quantum Fisher information matrix* $F_Q(\rho_{\boldsymbol{\theta}}) \in M_p(\mathbb{R})$ by

$$
\bigl[F_Q(\rho_{\boldsymbol{\theta}})\bigr]_{jk} = \frac{1}{2}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}}(L_j L_k + L_k L_j)\bigr) = \operatorname{Re}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}} L_j L_k\bigr).
$$

For a positive definite weight matrix $W \in M_p(\mathbb{R})$, the *Holevo Cramér–Rao bound* is

$$
C_H(\rho_{\boldsymbol{\theta}}, W) = \inf_{\mathbf{X}} \Bigl\{\operatorname{Tr}\bigl(W \operatorname{Re} Z(\mathbf{X})\bigr) + \bigl\|\sqrt{W}\,\operatorname{Im} Z(\mathbf{X})\,\sqrt{W}\bigr\|_1\Bigr\},
$$

where the infimum ranges over $p$-tuples $\mathbf{X} = (X_1, \dots, X_p)$ of Hermitian operators on $\mathcal{H}$ satisfying the local-unbiasedness constraint $\operatorname{Tr}((\partial_{\theta_k} \rho_{\boldsymbol{\theta}}) X_j) = \delta_{jk}$, and $[Z(\mathbf{X})]_{jk} = \operatorname{Tr}(\rho_{\boldsymbol{\theta}} X_j X_k)$.

**(1) Multiparameter matrix inequality.** (Helstrom 1976) Suppose $F_Q(\rho_{\boldsymbol{\theta}}) > 0$ is invertible. For every integer $M \ge 1$, every POVM on $\mathcal{H}^{\otimes M}$, and every locally unbiased estimator $\hat{\boldsymbol{\theta}}$ ($\mathbb{E}[\hat{\theta}_j] = \theta_j$ and $\partial_{\theta_k}\mathbb{E}[\hat{\theta}_j] = \delta_{jk}$), the covariance matrix satisfies the Loewner-order bound

$$
\operatorname{Cov}_{\boldsymbol{\theta}}(\hat{\boldsymbol{\theta}}) \succeq \frac{1}{M}\, F_Q(\rho_{\boldsymbol{\theta}})^{-1}.
$$

**(2) Weak-commutativity criterion.** (Matsumoto 2002; Ragy–Jarzyna–Demkowicz-Dobrzański 2016) For every positive weight matrix $W > 0$, $C_H(\rho_{\boldsymbol{\theta}}, W) \ge \operatorname{Tr}(W F_Q(\rho_{\boldsymbol{\theta}})^{-1})$, with equality if and only if the *weak-commutativity condition* holds:

$$
\operatorname{Im}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}} L_j L_k\bigr) = \frac{1}{2i}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}} [L_j, L_k]\bigr) = 0 \qquad \forall\, 1 \le j, k \le p.
$$

For single-copy locally unbiased estimators, $\operatorname{Tr}(W \operatorname{Cov}) \ge C_H(\rho_{\boldsymbol{\theta}}, W) \ge \operatorname{Tr}(W F_Q^{-1})$, so weak commutativity is necessary for saturating $\operatorname{Tr}(W F_Q^{-1})$; for pure-state models $\rho_{\boldsymbol{\theta}} = |\psi_{\boldsymbol{\theta}}\rangle\langle\psi_{\boldsymbol{\theta}}|$ (Matsumoto 2002, Theorem 1), weak commutativity is both necessary and sufficient for single-copy attainability of $F_Q(\rho_{\boldsymbol{\theta}})^{-1}$ by a projective measurement.

## Proof sketch

For any nonzero vector $\mathbf{c} \in \mathbb{R}^p$, applying the single-parameter Braunstein–Caves inequality to the directional derivative $\sum_j c_j \partial_{\theta_j}$ on $\rho_{\boldsymbol{\theta}}^{\otimes M}$ gives $\mathbf{c}^T F_{\mathrm{cl}}^{(M)} \mathbf{c} \le \mathbf{c}^T (M F_Q) \mathbf{c}$, so $F_{\mathrm{cl}}^{(M)} \preceq M F_Q$ in Loewner order. Inverting positive definite matrices and applying the classical multiparameter Cramér–Rao bound yields $\operatorname{Cov}(\hat{\boldsymbol{\theta}}) \succeq (F_{\mathrm{cl}}^{(M)})^{-1} \succeq (M F_Q)^{-1}$. For (2), the unique minimizer of $\operatorname{Tr}(W \operatorname{Re} Z(\mathbf{X}))$ subject to local unbiasedness is $X_j^* = \sum_k [F_Q^{-1}]_{jk} L_k$, which yields $\operatorname{Tr}(W \operatorname{Re} Z(\mathbf{X}^*)) = \operatorname{Tr}(W F_Q^{-1})$, while the commutator term $\|\sqrt{W}\operatorname{Im} Z(\mathbf{X}^*)\sqrt{W}\|_1$ vanishes if and only if $\operatorname{Im}\operatorname{Tr}(\rho_{\boldsymbol{\theta}} L_j L_k) = 0$ for all $j, k$.

## Depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Proof depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Sources

- K. Matsumoto, *A new approach to the Cramér–Rao-type bound of the pure-state model*, J. Phys. A: Math. Gen. 35 (2002), 3111–3123, Theorem 1. <https://doi.org/10.1088/0305-4470/35/13/307>
- S. Ragy, M. Jarzyna and R. Demkowicz-Dobrzański, *Compatibility in multiparameter quantum metrology*, Phys. Rev. A 94 (2016), 052108, Sections II and III. <https://doi.org/10.1103/PhysRevA.94.052108>
- C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976, Chapter VIII, Section 4.
