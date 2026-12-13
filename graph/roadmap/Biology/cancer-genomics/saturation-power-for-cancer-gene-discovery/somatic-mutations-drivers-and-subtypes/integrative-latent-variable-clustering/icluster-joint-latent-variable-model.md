# iCluster joint latent-variable model

Let $n$ tumours be profiled on $T$ molecular platforms, stacked into a data matrix $X \in \mathbb R^{d \times n}$ whose $d$ feature rows are each assigned to a platform $t$ (platforms may have different numbers of features); $X$ is any real matrix, and the model has no intercept term (the source centres the data). To find $K \ge 1$ subtypes, iCluster uses $K - 1$ shared latent coordinates. Its [parameters](../../../../../ComputerScience/machine-learning/unsupervised-learning/shared-gaussian-scores-for-matched-views/model.md) are the platform of each row, loadings $W \in \mathbb R^{d \times (K-1)}$ and noise variances $\psi_i > 0$; write $W_t$ for the rows of platform $t$ and $\Psi = \operatorname{diag}(\psi)$.

Given a lasso threshold $\lambda \ge 0$, initial parameters, a number $r$ of rounds for which the sparse EM updates all succeed ([iCluster fit](i-cluster-fit.md)), and initial $k$-means labels $a_0$ and centres $c_0$, the **iCluster joint latent-variable model** returns fitted parameters, a posterior-score matrix and a $k$-means run such that:

1. the fitted parameters are the result of $r$ [sparse EM updates](../../../../../ComputerScience/machine-learning/unsupervised-learning/shared-gaussian-scores-for-matched-views/sparse-step.md) of the initial ones, with the same assignment of rows to platforms;
2. under the fixed-parameter law of the fitted model, with a common latent matrix $Z \in \mathbb R^{(K-1) \times n}$, platform data $X_t$ and noise $E_t$:

    $$X_t = W_t Z + E_t, \qquad t = 1, \dots, T;$$

    the columns of $Z$ are independent $\mathcal N(0, I_{K-1})$; the columns of the stacked noise are independent $\mathcal N(0, \Psi)$, and those of $E_t$ are independent $\mathcal N(0, \Psi_t)$; the latent array is independent of the noise, and the noise is independent across platforms; the joint law of $(Z, (X_t)_t)$ is the [iCluster model](../../i-cluster-model.md);
3. the covariance $WW^\top + \Psi$ is positive definite, the columns of the stacked data are independent $\mathcal N(0, WW^\top + \Psi)$, and the posterior mean of the latent columns given the whole observed array is, almost surely,

    $$\mathbb E[Z \mid X] = W^\top (WW^\top + \Psi)^{-1} X;$$

4. the [EM objective](../../../../../ComputerScience/machine-learning/unsupervised-learning/shared-gaussian-scores-for-matched-views/em-objective.md) of a candidate parameter at the current one is the sum over the tumours of the expected complete-data criterion under the current posterior law $\mathcal N\big(W^\top(WW^\top+\Psi)^{-1}x_j,\ I - W^\top (WW^\top+\Psi)^{-1} W\big)$ of the scores, minus the lasso penalty $\lambda \sum_{i,k} |W_{ik}|$;
5. the score matrix of the supplied data is $W^\top (WW^\top + \Psi)^{-1} X$, computed with the fitted parameters;
6. the labels and centres form a [Lloyd $k$-means run](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/is-run.md) on the score columns, starting from $a_0$ and $c_0$.

The sparse EM update is not asserted to maximize the objective, and neither convergence nor global optimality of the $k$-means run is claimed.

## Sources

- R. Shen, A. B. Olshen, M. Ladanyi, "Integrative clustering of multiple genomic data types using a joint latent variable model with application to breast and lung cancer subtype analysis", Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4, <https://doi.org/10.1093/bioinformatics/btp543>.
- K. A. Hoadley, C. Yau, T. Hinoue, et al., "Cell-of-origin patterns dominate the molecular classification of 10,000 tumors from 33 types of cancer", Cell 173 (2018), 291–304, <https://doi.org/10.1016/j.cell.2018.03.022> (PMC5957518), STAR Methods "Integrative clustering with iCluster".
