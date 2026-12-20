# Gaussian one-class SVM score

For a positive integer $d$ and bandwidth $\sigma>0$, let $\mathcal H_\sigma$
be the real reproducing kernel Hilbert space on $\mathbb R^d$ with kernel

$$
k_\sigma(x,z)=(\sqrt{2\pi}\,\sigma)^{-d}
\exp\left(-\frac{\|x-z\|^2}{2\sigma^2}\right),
$$

where $\|\cdot\|$ is the Euclidean norm. Fix $\lambda>0$. Given $n\ge 1$
observations $X_1,\ldots,X_n$ in $\mathbb R^d$, the one-class support vector
machine treats each observation as having label $+1$. With hinge loss
$u\mapsto\max\{0,1-u\}$, its score is the minimizer

$$
\widehat f_{n,\sigma}=\underset{f\in\mathcal H_\sigma}{\arg\min}
\left\{\frac{1}{n}\sum_{i=1}^n\max\{0,1-f(X_i)\}
+\lambda\|f\|_{\mathcal H_\sigma}^2\right\}.
$$

## Depends on

- [Scalar kernel of a real reproducing kernel Hilbert space](../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/kernel-value.md)
- [Regularized risk in a reproducing kernel Hilbert space](../../../../Analysis/hilbert-spaces/representer-theorem/regularized-risk.md)

## Proof depends on

None.

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), equation (2) and the positive-label convention on p. 818, §2, pp. 819–820, Theorem 8, p. 823, and §8.1, p. 849.
