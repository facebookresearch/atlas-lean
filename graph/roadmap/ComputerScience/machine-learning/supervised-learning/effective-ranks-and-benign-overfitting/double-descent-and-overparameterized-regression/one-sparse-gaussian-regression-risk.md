# Squared prediction error for a one-sparse Gaussian signal

Let $d$ be a positive integer, let $\lambda_1,\ldots,\lambda_d>0$, and let the test feature vector $Z$ have distribution $\mathcal N(0,\operatorname{diag}(\lambda_1,\ldots,\lambda_d))$. Fix $t\in\{1,\ldots,d\}$ and a coefficient vector $w\in\mathbb R^d$. The noiseless response is $Z_t/\sqrt{\lambda_t}$ and the prediction is $\langle w,Z\rangle$. Put $S=\sqrt{\lambda_t}w_t$ and $N=(\sum_{1\le j\le d,\,j\ne t}\lambda_j w_j^2)^{1/2}$, with an empty sum equal to zero. The mean squared prediction error, with expectation over $Z$ alone, is $\mathbb E[(Z_t/\sqrt{\lambda_t}-\langle w,Z\rangle)^2]=(1-S)^2+N^2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai, Classification vs regression in overparameterized regimes: Does the loss function matter?, Journal of Machine Learning Research 22(222) (2021), published version https://jmlr.org/papers/v22/20-603.html, Section 5.2, Proposition 17, equation (17), with notation in equations (14)–(16).
