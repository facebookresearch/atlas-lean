# Naive Bayes parameters for binary and bounded continuous inputs

Let $Y$ take labels $T,F$ with positive probabilities $\pi_b=\Pr(Y=b)$, and let $X$ have $n\ge 1$ coordinates. In an i.i.d. sample $(x_k,y_k)_{k=1}^m$ from the law of $(X,Y)$, with $m\ge 1$, let $N_b$ count examples of class $b$ and $N_{ib}$ those in class $b$ with coordinate $i$ equal to one. Write $x_{ki}$ for coordinate $i$ of example $k$.

For $X\in\{0,1\}^n$, the feature parameters are $q_{ib}=\Pr(X_i=1\mid Y=b)$. With smoothing parameter $\ell\ge 0$, the estimates are

$$
\widehat\pi_b=\frac{N_b+\ell}{m+2\ell},\qquad
\widehat q_{ib}=\frac{N_{ib}+\ell}{N_b+2\ell}.
$$

The second ratio is undefined when $\ell=N_b=0$.

For $X\in[0,1]^n$, the Gaussian fit uses a mean for each coordinate and class but only one variance per coordinate. Its population parameters are

$$
\mu_{ib}=\mathbb E[X_i\mid Y=b],\qquad
\sigma_i^2=\mathbb E_Y[\operatorname{Var}(X_i\mid Y)].
$$

For the continuous case, use the class frequencies, class means and diagonal entries of the pooled covariance estimate from Gaussian discriminant analysis:

$$
\widehat\pi_b=\frac{N_b}{m},\qquad
\widehat\mu_{ib}=\begin{cases}
N_b^{-1}\sum_{k:y_k=b}x_{ki} & N_b>0,\\
0 & N_b=0,
\end{cases}
\qquad
\widehat\sigma_i^2=\frac{1}{m}\sum_{k=1}^m(x_{ki}-\widehat\mu_{i,y_k})^2.
$$

The zero mean for an absent class is a convention for the statistic. The pooled variance statistic allows zero, even with both classes present. Zero is not an admissible variance for a Gaussian density. The fit does not require Gaussian data.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Parameters of a categorical naive Bayes model](../naive-bayes-classifiers/params.md)
- [Class count](../naive-bayes-classifiers/class-count.md)
- [Feature-value count in a class](../naive-bayes-classifiers/feat-count.md)
- [Parameters of Gaussian discriminant analysis](../gaussian-discriminant-analysis/params.md)
- [Maximum likelihood parameters of Gaussian discriminant analysis](../gaussian-discriminant-analysis/mle.md)
- [Class sample means](../gaussian-discriminant-analysis/mle-mean.md)
- [Pooled covariance estimate](../gaussian-discriminant-analysis/mle-cov.md)
- [Within-class scatter matrix](../gaussian-discriminant-analysis/scatter.md)
- [Likelihood in Gaussian discriminant analysis](../gaussian-discriminant-analysis/likelihood.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None.

## Sources

- A. Y. Ng and M. I. Jordan, [*On Discriminative vs. Generative classifiers: A comparison of logistic regression and naive Bayes*](https://proceedings.neurips.cc/paper_files/paper/2001/file/7b7a53e239400a13bd6be6c91c4f6c4e-Paper.pdf), Advances in Neural Information Processing Systems 14 (2001), §2, PDF p. 2, equation (1) for binary inputs and the paragraph after (2) for the continuous population parameters.
- For the continuous sample statistics, including the empty-class convention: [Gaussian discriminant analysis in ATLAS](https://github.com/facebookresearch/atlas-lean/blob/1ef98318e48de26606b8b29894b50311168a4fdb/library/CSLibExt/MachineLearning/Generative/GaussianDiscriminant.lean#L340-L362), `Params.mleMean` and `Params.mle` (lines 340 to 362), `Params.scatter_eq` and `Params.mleCov` (lines 429 to 468, diagonal entries).
