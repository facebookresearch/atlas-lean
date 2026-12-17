# Sign disagreement probability for a one-sparse Gaussian signal

Let $d\ge 2$ be an integer, let $\lambda_1,\ldots,\lambda_d>0$, and let the test feature vector $Z$ have distribution $\mathcal N(0,\operatorname{diag}(\lambda_1,\ldots,\lambda_d))$. Fix $t\in\{1,\ldots,d\}$ and $w\in\mathbb R^d$. Put $S=\sqrt{\lambda_t}w_t$ and $N=(\sum_{1\le j\le d,\,j\ne t}\lambda_j w_j^2)^{1/2}$, and assume $N>0$. Use $\operatorname{sgn}(u)=1$ for $u\ge 0$ and $-1$ otherwise. The probability over $Z$ that the predicted sign differs from the noiseless label is $\Pr[\operatorname{sgn}(\langle w,Z\rangle)\ne\operatorname{sgn}(Z_t/\sqrt{\lambda_t})]=\tfrac12-\tfrac1\pi\arctan(S/N)$, where $\arctan$ takes values in $(-\pi/2,\pi/2)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai, Classification vs regression in overparameterized regimes: Does the loss function matter?, Journal of Machine Learning Research 22(222) (2021), published version https://jmlr.org/papers/v22/20-603.html, Section 5.2, Proposition 17, equation (18), with notation in equations (14)–(16).
