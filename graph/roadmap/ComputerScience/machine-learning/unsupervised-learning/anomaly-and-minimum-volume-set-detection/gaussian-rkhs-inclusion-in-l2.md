# Inclusion of the Gaussian kernel space in $L^2$

Let $d\ge 1$ be an integer. For $s>0$, let $\mathcal H_s$ be the real
reproducing kernel Hilbert space on $\mathbb R^d$ for the normalized Gaussian
kernel of bandwidth $s$ used in the one-class SVM score. For $0<\sigma<\tau$,

$$
\mathcal H_\tau\subseteq\mathcal H_\sigma\subseteq L^2(\mathbb R^d,dx).
$$

Here $dx$ is Lebesgue measure and the second inclusion sends a function to
its almost-everywhere equivalence class.

## Depends on

- [Gaussian one-class SVM score](gaussian-one-class-svm-score.md)
- [Scalar kernel of a real reproducing kernel Hilbert space](../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/kernel-value.md)
- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- The Fourier representation of the Gaussian kernel norm in Vert and Vert, §3.1, equation (12).
- [Fourier transform of a Gaussian on a real inner product space](../../../../Analysis/harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): with angular frequency $2\pi w$ in equation (9).
- [Plancherel inner-product identity on $L^2$](../../../../Analysis/harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): with the same frequency conversion in equation (8).

## Sources

- R. Vert and J.-P. Vert, [*Consistency and Convergence Rates of One-Class SVMs and Related Algorithms*](https://jmlr.org/papers/volume7/vert06a/vert06a.pdf), Journal of Machine Learning Research 7 (2006), equation (2), p. 818, and §3.1, Lemma 11(1), equation (13), p. 825, with proof on p. 826 and equations (8), (9) and (12) on p. 825.
