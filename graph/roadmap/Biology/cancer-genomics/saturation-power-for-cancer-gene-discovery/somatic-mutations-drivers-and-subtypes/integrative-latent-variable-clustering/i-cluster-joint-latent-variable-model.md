# Fitted iCluster model, its posterior scores and a k-means run on the scores

There are `n` matched tumour columns, `T` platforms, `d` stacked feature rows and `K - 1`
shared latent coordinates, with `K > 0`. Platform rows are fibers of `view`, allowing
unequal feature counts. Centered data use no intercept; Gaussian samples need not have
exactly zero empirical row means. Noise variances are strictly positive, as required by
`Model`, so the covariance is invertible without a rank condition on the loadings.

The output contains fitted parameters, their posterior-score matrix, and a Lloyd k-means
run with `K` labels. Its defining conditions specify the common latent matrix, the platform
factor equations, independent standard-Gaussian latent columns, independent diagonal-Gaussian
noise columns independent of the latent array and across platforms, and the stacked Gaussian
law with covariance `W Wᵀ + diag(ψ)`. The posterior mean conditioned on the whole observed
array is `Wᵀ (W Wᵀ + diag(ψ))⁻¹ X` almost surely under the fixed-parameter law of the fitted
model; fitted scores of the supplied data use this same matrix formula.

Fitting uses `rounds` sparse EM updates and the posterior-expectation objective minus the
lasso penalty on loadings. The domain requires successful updates; zero rounds retain the
initial model. The threshold-and-normalize update is not asserted to be an exact maximizer.
K-means starts from the supplied labels and centers; labels may be empty and no global
optimality or convergence claim is imposed.

## Sources

- R. Shen, A. B. Olshen and M. Ladanyi, "Integrative clustering of multiple genomic data types using a joint latent variable model with application to breast and lung cancer subtype analysis", Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4, <https://doi.org/10.1093/bioinformatics/btp543>.
- K. A. Hoadley, C. Yau, T. Hinoue et al., "Cell-of-origin patterns dominate the molecular classification of 10,000 tumors from 33 types of cancer", Cell 173 (2018), 291–304, STAR Methods "Integrative clustering with iCluster", <https://doi.org/10.1016/j.cell.2018.03.022>.
