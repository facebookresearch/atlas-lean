# Ridge bounds at a fixed well-conditioned split

For the sub-Gaussian design, fix $0\le\gamma<1$ and $L>0$. There is a constant $c>1$ depending only on $\sigma_x,\gamma,L$. Take a real penalty $\lambda$, an integer $0\le k<n/c$ with $\lambda_{k+1}>0$ and $0\le\delta<1-ce^{-n/c}$. Suppose that $\operatorname{NoncritReg}(k,\gamma)$ and $\operatorname{CondNum}(k,\delta,L)$ hold.

Then $\rho_k>c^{-1}$. With probability at least $1-\delta-ce^{-n/c}$ over $X$, the dual ridge bias and normalized variance satisfy

$$
\frac Bc\le T_k+H_k\left(\frac{D_k}{n}\right)^2,
\qquad \frac Vc\le\frac{k}{n}+\frac{nQ_k}{D_k^2}.
$$

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Bias and normalized variance of the dual ridge estimate](ridge-bias-and-normalized-variance.md)
- [Tail effective rank and conditioning for ridge regression](ridge-tail-effective-rank.md)

## Proof depends on

- [Ridge bias and variance bounds from the inverse tail spectrum](ridge-bounds-from-inverse-tail-spectrum.md)
- Control of the extreme tail eigenvalues and the rank ratio from the trace and condition number (proof of Lemma 25).

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §6.1, Corollary 6, p. 19; Appendix I.1, pp. 60–62, and Appendix D, pp. 43–44 (proof of Lemma 25).
