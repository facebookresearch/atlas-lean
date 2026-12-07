# Sparse full-factorial decomposition of higher-order epistasis

Let $L$ binary mutations be indexed by $[L]=\{1,\dots,L\}$, and let a genotype be identified with the set $S\subseteq[L]$ of mutations it carries, $\varnothing$ being the ancestor. Code genotype $S$ by indicators $x_k=\mathbf 1[k\in S]$ and consider the saturated model

$$m_S=\sum_{T\subseteq S}\beta_T,\qquad\text{equivalently}\qquad y=\sum_{T\subseteq[L]}\beta_T\prod_{k\in T}x_k+\varepsilon,$$

where $m_S$ is the mean phenotype of genotype $S$. Then:

1. **Möbius inversion** (derived on this page; the source fits the model by regression and does not state this inversion). The coefficients are determined by the $2^L$ means,

$$\beta_T=\sum_{S\subseteq T}(-1)^{|T|-|S|}\,m_S,$$

and unpenalized least squares on replicated data recovers them with each $m_S$ replaced by the cell sample mean (also derived on this page). The order of $\beta_T$ is $|T|$; for $|T|=2$ it is the interaction contrast $m_{\{k,l\}}-m_{\{k\}}-m_{\{l\}}+m_\varnothing$.
2. **Contexts as factors.** Adding categorical background factors with $a_1,\dots,a_r$ levels and all their interactions with the mutations gives a saturated model with $2^L\prod_t a_t$ coefficients, one per genotype-by-context cell. For three mutations, three species backgrounds of the enzyme and three protein-quality-control backgrounds this is $2^3\cdot3\cdot3=72$, the number of terms the source reports for its full model $Z \sim S \times C \times P21L \times A26T \times L28R$ (this count includes the intercept $\beta_\varnothing$).
3. **Sparse estimation.** Because the saturated model interpolates the cell means, interactions are selected by penalized regression on standardized phenotypes. Writing $\beta_0 = \beta_\varnothing$ for the intercept and $\beta_{-0} = (\beta_T)_{T \ne \varnothing}$ for the remaining coefficients, with $X_{-0}$ the corresponding non-constant columns, and $s_j$ the standard deviation (divisor $N$) of column $j$ (reflecting `glmnet`'s default internal column standardization with coefficients reported on the original scale), the source's `glmnet` fit solves

$$(\hat\beta_0, \hat\beta_{-0})=\arg\min_{\beta_0,\,\beta_{-0}}\ \frac{1}{2N}\|y-\beta_0\mathbf 1-X_{-0}\beta_{-0}\|_2^2+\lambda\Bigl[\alpha\sum_{j\ne 0} s_j|\beta_j|+\tfrac{1-\alpha}{2}\sum_{j\ne 0} s_j^2\beta_j^2\Bigr],$$

so the intercept is **not penalized** (the `glmnet` default), unlike a penalty on the full coefficient vector including $\beta_\varnothing$. The source uses $\alpha=1$ (the lasso) and the largest $\lambda$ within one cross-validated standard error of the minimum (leave-one-out cross-validation, $\lambda_{\min}+1\,\mathrm{SE}$). It takes nonzero coefficients as evidence that the corresponding variable or interaction affects the phenotype.

## Depends on

- [Reciprocal sign epistasis, multiple peaks and the small-face limitation](../../../../../population-genetics/selection-migration-and-transmission/fitness-landscapes/epistasis-and-landscape-structure.md)
- [Lasso objective](../../../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/lasso.md)

## Proof depends on

- [Möbius inversion formula](../../../../../../Order/ordered-sets/incidence-algebras-and-the-m-bius-function/moebius-inversion-iff.md)
- [Closed-form solution of the normal equations](../../../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/normal-inv.md)

## Expansion

Item 1 is Möbius inversion on the Boolean lattice: $m_S=\sum_{T\subseteq S}\beta_T$ is the zeta transform, and the alternating sum is its inverse; with one column per cell the design matrix is square and invertible, so least squares fits every cell mean exactly. The coefficients depend on the coding: with $0/1$ indicators they are effects relative to the ancestor, while $\pm1$ coding gives Walsh (Fourier) coefficients that average over backgrounds, so orders and signs reported under one coding do not transfer to the other. Fitting the within-context model separately in each background, as the source does with phenotypes normalized within each species-by-environment group, shows directly how the same mutation set has different interaction coefficients in different environments. In the source's data on trimethoprim resistance and protein abundance of dihydrofolate reductase, interactions in total contributed more to IC50 than main effects, and the largest single coefficient for abundance was third order.

The lasso's selection is a modeling choice, not a test: nonzero coefficients carry no error control, and correlated columns can trade off. Item 1 (Möbius inversion and the least-squares interpolation of cell means), the coding remark and the explicit penalized objective are supplied here; the source reports the model formulas, the `glmnet`/`cv.glmnet` settings ($\alpha$, the one-standard-error rule, leave-one-out cross-validation) and the fitted coefficients. `glmnet` also standardizes predictor columns internally by default before applying the penalty; the source does not report changing that default.

## Sources

- R. F. Guerrero, S. V. Scarpino, J. V. Rodrigues, D. L. Hartl and C. B. Ogbunugafor, "Proteostasis environment shapes higher-order epistasis operating on antibiotic resistance", Genetics 212 (2019), 565–575, Materials and Methods ("Statistical analysis": initial generalized linear models and "Regularized regressions") and Results ("Decomposition of epistasis for IC50", "Decomposition of epistasis for protein abundance", "Epistatic effects of SNPs across PQC contexts"), <https://doi.org/10.1534/genetics.119.302138> (PMC6553834).
