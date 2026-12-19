# Sub-Gaussian error of the Lugosi–Mendelson radius estimator

The target is the radius bound in Theorem 8 of the Lugosi–Mendelson survey.
Let $0<\delta<1$, set $k=\lceil 200\log(2/\delta)\rceil$ with natural
logarithm, and take positive integers $d,m$ and $n=km$. Let
$X_1,\ldots,X_n$ be independent copies of a random vector in $\mathbb R^d$
with mean $\mu$ and finite covariance matrix $\Sigma$. Fix a partition
into $k$ blocks of size $m$ and write $Z_j$ for their arithmetic means.

For $a\in\mathbb R^d$, let $T_a$ consist of those $x$ with
$\|Z_j-x\|_2\le\|Z_j-a\|_2$ for at least half the blocks. Let $\hat\mu$
be a measurable choice of minimizer of $a\mapsto\sup_{x\in T_a}\|x-a\|_2$.
The proposed sub-Gaussian guarantee is

$$
\mathbb P\bigl(\|\hat\mu-\mu\|_2\le r\bigr)\ge 1-\delta,
\qquad
r=\max\left\{960\sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}},
240\sqrt{\frac{\lambda_{\max}(\Sigma)\log(2/\delta)}{n}}\right\}.
$$

Here $\operatorname{Tr}$ is the trace and $\lambda_{\max}$ is the largest
eigenvalue. The confidence parameter enters only the second term of the
maximum.

## Depends on

- [Lugosi–Mendelson median-of-means tournament estimator](../median-of-means-tournament-estimator.md)
- [Sub-Gaussian mean estimation criterion](../sub-gaussian-mean-estimation-criterion.md)
- [Mean Vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Covariance matrix of a random vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Squared loss comparisons on a block](block-loss-comparison.md)
- [Error of a tournament radius minimizer](radius-reduction.md)
- [A block margin in a fixed direction](fixed-direction-margin.md) for the survey's covering argument.
- [McDiarmid's inequality, upper tail](../../../../../Probability/concentration-inequalities/mcdiarmid-s-inequality/measure-real-sub-integral-ge-le-of-bound.md)

## Expansion

- For $r>0$, justify the passage from fixed directions to a simultaneous bound: with probability at least $1-\delta$, every unit $u$ has fewer than $k/2$ indices with $\langle Z_j-\mu,u\rangle\ge r/2$.
- Supply a covering estimate sufficient for the union bound in the survey's proof of Lemma 1, or control the supremum of the counts directly using a Lipschitz majorant and bounded differences.
- Treat zero covariance separately and justify measurable selection of a radius minimizer.
- Check the bound with the original sample size in the denominator when $k\le n$ does not divide $n$ and the last $n-k\lfloor n/k\rfloor$ observations are discarded.
- Establish the extension to a separable real Hilbert space with finite covariance trace, using the operator norm of the covariance in place of $\lambda_{\max}$.

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, [arXiv:1906.04280v1](https://arxiv.org/abs/1906.04280v1) (2019), §3.4, (3.3) and Theorem 8 with the paragraph following it, pp. 24–25, for the equal blocks, radius estimator, constants and Hilbert space target; Theorem 9 and Lemma 1, pp. 25–30, for the uniform comparison and covering argument.
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, [Foundations of Computational Mathematics 19(5) (2019), 1145–1190](https://doi.org/10.1007/s10208-019-09427-x), Theorems 8 and 9 (not read; unverified).
- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, [arXiv:1702.00482v1](https://arxiv.org/abs/1702.00482v1) (2017), §2, (2.1) and Theorems 1 and 2, pp. 4–6, for the related diameter estimator and its majority comparison.
- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, [The Annals of Statistics 47(2) (2019), 783–794](https://doi.org/10.1214/17-AOS1639), Theorem 1 (not read; unverified).
