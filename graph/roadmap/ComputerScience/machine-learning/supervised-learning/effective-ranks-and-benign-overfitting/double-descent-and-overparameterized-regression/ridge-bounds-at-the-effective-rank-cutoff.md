# Ridge bounds at the effective-rank cutoff

For the sub-Gaussian design, fix $b>0$, $0\le\gamma<1$ and $L>0$. There are positive constants $c,c',L'$ depending only on $\sigma_x,b,\gamma,L$, with $c>1$. For a real penalty $\lambda$, suppose that an integer $0\le\bar k<n/c$ with $\lambda_{\bar k+1}>0$ and a number $0\le\delta<1-ce^{-n/c}$ satisfy

$$
\operatorname{NoncritReg}(\bar k,\gamma),\qquad
\operatorname{CondNum}(\bar k,\delta,L).
$$

Use the first $j<\bar k$ with $\rho_j>b$ as $k$ if there is one; otherwise use $k=\bar k$. Thus when $k^*$ exists, $k=\min\{\bar k,k^*\}$.

With probability at least $1-ce^{-n/c}-\delta$ over $X$, the dual ridge bias and normalized variance satisfy

$$
\frac Bc\le T_k+H_k\left(\frac{D_k}{n}\right)^2,
\qquad \frac Vc\le\frac{k}{n}+\frac{nQ_k}{D_k^2}.
$$

In addition, $\rho_k\ge c^{-1}$ and both of the following hold:

$$
\operatorname{NoncritReg}(k,\gamma),\qquad
\operatorname{CondNum}(k,\delta+c'e^{-n/c'},L').
$$

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Bias and normalized variance of the dual ridge estimate](ridge-bias-and-normalized-variance.md)
- [Tail effective rank and conditioning for ridge regression](ridge-tail-effective-rank.md)

## Proof depends on

- [Ridge bounds at a fixed well-conditioned split](ridge-bounds-at-a-fixed-split.md)
- Transfer of the two assumptions to the first crossing when it precedes the given split (Lemma 11 in the proof of Theorem 1, with the tail-sum comparison of Lemma 12).

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §4, Theorem 1, (4)–(5) and proof, pp. 11–12; §6.1, Corollary 6, p. 19 (unchanged split); §6.3, Lemma 11, p. 21, Appendix D, pp. 44–46, and Appendix I.3, Lemma 12, p. 65 (transfer).
