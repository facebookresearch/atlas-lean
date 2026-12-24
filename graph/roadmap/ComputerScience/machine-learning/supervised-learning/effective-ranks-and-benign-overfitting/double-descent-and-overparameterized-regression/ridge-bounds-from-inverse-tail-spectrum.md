# Ridge bias and variance bounds from the inverse tail spectrum

For the sub-Gaussian design and any real penalty $\lambda$, there is a constant $c>1$ depending only on $\sigma_x$ with the following property. For each integer $0\le k<n/c$ with the head norm $H_k$ defined, with probability at least $1-ce^{-n/c}$ over $X$ the following implication holds.

If $A_k$ is positive definite, let $M$ and $m$ be the largest and smallest eigenvalues of $A_k^{-1}$, respectively, and put $F=1+\max\{0,-\lambda\}M$. Then the dual ridge bias and normalized variance satisfy

$$
\frac Bc\le T_k\left(1+\frac{M^2}{m^2}+n\lambda_{k+1}MF\right)
+H_k\left(\frac{1}{n^2m^2}+\frac{\lambda_{k+1}MF}{nm^2}\right),
$$

$$
\frac Vc\le\frac{M^2}{m^2}\frac{k}{n}+n M^2 Q_k.
$$

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Bias and normalized variance of the dual ridge estimate](ridge-bias-and-normalized-variance.md)
- [Tail effective rank and conditioning for ridge regression](ridge-tail-effective-rank.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)

## Proof depends on

- The deterministic bounds on the two parts of the error (Lemmas 27 and 28, using the identity (16)).
- Concentration of sums of squared norms (Lemma 21) and of the whitened head sample covariance ((25)–(26)).

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §6.1, Theorem 5, p. 17; Appendix I.1, pp. 57–60 (proof), with Appendix C, p. 36, and Appendices F–H, pp. 52–57.
