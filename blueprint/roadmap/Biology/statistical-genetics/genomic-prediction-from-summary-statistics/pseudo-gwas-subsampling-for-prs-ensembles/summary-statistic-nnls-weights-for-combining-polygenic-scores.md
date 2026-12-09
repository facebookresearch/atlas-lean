# Summary-statistic NNLS weights for combining polygenic scores

**Setting.** For a target population `$k$`, let `$P_s=[\bar\beta_s^{(1)},\dots,\bar\beta_s^{(r)}]$` collect `$r>0$` per-SNP polygenic-score weight vectors (for example from several multi-population PRS methods and several source populations), fitted on training summary statistics, for each of four tuning splits `$s=1,\dots,4$`. The tuning matrices `$X_s$`, `$P_s$`, the LD matrix `$D$`, and tuning marginal statistics `$\tilde\beta_s^{\rm tune}$` use a finite LD-pruned SNP set of size `$m$`. With individual-level tuning data `$(y_s,X_s)$` and positive finite sample counts `$n_s$`, the ensemble weights are

$$
\hat\omega_s=\arg\min_{\omega\ge 0}\ \lVert y_s-X_sP_s\omega\rVert_2^2 .
$$

Assume the exact moment identities `$X_s^\top X_s=n_sD$` and `$X_s^\top y_s=n_s\tilde\beta_s^{\rm tune}$`, and positive definiteness of `$P_s^\top DP_s$`, for each split. These assumptions give an exact in-sample specialization of the reference-LD approximations, not an approximation-error bound or an asymptotic assertion.

**Statement.** Every quantity needed by the Lawson-Hanson active-set algorithm for this nonnegative least squares problem is a function of tuning summary statistics `$\tilde\beta_s^{\rm tune}$` and the LD matrix `$D$`, via

$$
(X_sP_s)^\top(y_s-X_sP_s\omega)=n_s\bigl(P_s^\top\tilde\beta_s^{\rm tune}-P_s^\top DP_s\,\omega\bigr),\qquad
\bigl((X_sP_{s,A})^\top X_sP_{s,A}\bigr)^{-1}(X_sP_{s,A})^\top y_s=(P_{s,A}^\top DP_{s,A})^{-1}P_{s,A}^\top\tilde\beta_s^{\rm tune},
$$

for any active set `$A$`, with inverses acting on the active index set, including the empty set. Running the algorithm with these substitutions (gradient entry, restricted least squares on `$A$`, step-back to keep `$\omega\ge 0$`, release of zeroed indices) terminates at the unique minimizer of the summary-statistic quadratic `$\omega^\top P_s^\top DP_s\,\omega-2\omega^\top P_s^\top\tilde\beta_s^{\rm tune}$` over `$\omega\ge 0$`. This minimizer is also the unique minimizer of the tuning residual sum of squares.

In exact arithmetic, runs start with zero weights and an empty active set. The outer phase enters an inactive index maximizing a positive residual correlation, with arbitrary tie resolution. The inner phase accepts a strictly positive restricted solution or takes the minimum-ratio step to the nonnegative boundary and releases all zeroed active indices. Runs exist, remain feasible throughout, and every run reaches a terminal state after finitely many transitions and repeats that state thereafter.

The final score averages the weights over pseudo-GWAS splits, `$\omega=\tfrac14\sum_{s=1}^4\omega_s$`, yielding nonnegative weights, and applies them to scores refitted on the full data, `$\bar\beta^{\rm ens}=P_{\rm full}\omega$`. Here `$P_{\rm full}$` is indexed by the full, unpruned SNP set of independently specified finite size `$m_{\rm full}$`; no equality or correspondence with the LD-pruned tuning SNP index set is assumed. The Gaussian data-fission prerequisite supplies the pseudo-GWAS split context; no Gaussian law or unproved prerequisite is assumed here.

## Expansion

The least squares objective depends on the data only through $X^\top X/N_{\rm tune}\approx D$ and $X^\top y/N_{\rm tune}=\tilde\beta^{\rm tune}$, so the Karush-Kuhn-Tucker conditions of NNLS and every step of the active-set method translate verbatim into summary-statistic form. Nonnegativity keeps the ensemble interpretable and acts as regularization against overfitting to correlated component scores. Because the tuning half must be independent of the training half, the weights are only trustworthy when combined with an independence-preserving split such as Gaussian data fission on LD-pruned SNPs, where $D\approx I$.

Statement prerequisites:

- [Gaussian data fission of GWAS summary statistics](gaussian-data-fission-of-gwas-summary-statistics.md)

## Sources

- Xu L, Dong Y, Zeng X, Bian Z, Zhou G, Guan L, Zhao H. MIXPRS enables multi-population and multi-method polygenic risk scores using summary statistics. *Nature Genetics* (2026). <https://doi.org/10.1038/s41588-026-02637-4>. PMCID: PMC13364660. Methods, Steps 2-3, Algorithm 1.
- Lawson CL, Hanson RJ. *Solving Least Squares Problems*. SIAM (1995).
