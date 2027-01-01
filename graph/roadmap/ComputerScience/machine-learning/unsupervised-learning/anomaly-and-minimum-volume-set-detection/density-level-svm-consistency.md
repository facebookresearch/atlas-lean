# Consistency of weighted support vector machines for density levels

The consistency question concerns a compact metric space $X$, Borel probability measures
$Q,\mu$ with $dQ=h\,d\mu$, a measurable density $h:X\to[0,\infty)$ and $\rho>0$ with
$\mu\{h=\rho\}=0$. Set $s=1/(1+\rho)$ and $P=Q\ominus_s\mu$. The kernel $k$ is universal:
it is continuous and positive definite, and its real reproducing kernel Hilbert space is dense
in the continuous real functions on $X$ for the supremum norm.

For $n$ independent pairs with common law $Q\otimes\mu$, let $T,T'$ be their first and second
coordinate samples. The targets are convergence in probability of the classification risk
to $R_P^*$ and of the density level error to zero for the source's weighted hinge-loss support
vector machines without and with offset, (5) and (6) of §3 (p. 219), with the expectation over
$\mu$ replaced by the empirical mean over $T'$ and regularization parameters $\lambda_n$.

## Expansion

- State the weighted hinge-loss objectives (5) and (6) of §3 (p. 219), without and with offset, and their two-sample versions with the empirical mean over $T'$, on a definition page, and link it here.
- Establish a valid classification consistency statement for the paired sample, including the offset and Gaussian cases, rather than assuming a correction to Theorem 12.
- Justify the transfer to density level error separately for each paired score, accounting for the different offset score in Corollary 13.

## Remarks

The source's claims beyond the statement above. In Theorem 12 (p. 220), for positive
$\lambda_n\to0$ with $n\lambda_n^2\to\infty$, the displayed claim for the score $g_n$ of the
two-sample objective without offset, computed from $(T,T')$ with $\lambda=\lambda_n$, is, for
every $\varepsilon>0$,

$$
(Q\otimes\mu)^n\{R_P(g_n)\le R_P^*+\varepsilon\}\longrightarrow0.
$$

This limit is false as printed. The proof sketch on p. 220 does not establish a corrected limit.
The same passage replaces the growth condition by $n\lambda_n^2/\log n\to\infty$ with
offset, or by $n\lambda_n^{1+\delta}\to\infty$ for some $\delta>0$ in either case for a
Gaussian radial basis kernel. The Euclidean form used in §4 (p. 222) is
$k(x,x')=\exp(-\sigma^2\|x-x'\|^2)$ with parameter $\sigma^2>0$.

Corollary 13 (p. 220) claims convergence of the density level error to zero in probability.
Its score without offset uses $T,T',\lambda_n$, but the offset score uses $T,\mu,\lambda$:
this is the exact reference expectation in (6), not the empirical mean over $T'$ (p. 219).
The corollary therefore does not settle consistency for the paired offset score.

## Depends on

- [Soft-margin support vector machine objective](../../supervised-learning/logistic-regression-and-support-vector-machines/svm-objective.md): the hinge loss and unpenalized offset.
- [Regularized risk in a reproducing kernel Hilbert space](../../../../Analysis/hilbert-spaces/representer-theorem/regularized-risk.md)
- [Symmetric difference error for density level detection](density-level-detection-error.md)
- [Labelled mixture for density level detection](labelled-mixture-for-density-level-detection.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Positive-definite kernel](../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)
- [Scalar kernel of a real reproducing kernel Hilbert space](../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/kernel-value.md)
- [Convergence in measure in the textbook ε-formulation](../../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Consistency for density levels and for classification](density-level-risk-equivalence.md)
- [Hoeffding's inequality for a bounded function of the coordinates of a product measure](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-pi-le-abs-sum-sub-integral-le.md)
- Concentration for the weighted hinge loss on pairs and the regularized kernel consistency argument cited in the proof sketch.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §2, p. 213 (null level), and §3, pp. 219–220, especially Theorem 12, its proof sketch and Corollary 13. The sketch refers to I. Steinwart, *Consistency of support vector machines and other regularized kernel machines*, IEEE Transactions on Information Theory 51 (2005), Lemma III.5 and subsequent argument (not read; unverified).
