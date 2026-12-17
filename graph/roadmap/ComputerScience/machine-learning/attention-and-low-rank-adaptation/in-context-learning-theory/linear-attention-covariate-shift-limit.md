# Prediction limit under a change of covariate covariance

Let $d\ge 1$ be an integer, let $\Lambda$ and $\Lambda_{\mathrm{test}}$ be real symmetric positive definite $d\times d$ matrices, and fix $w,x_q\in\mathbb R^d$. Draw an independent, identically distributed sequence $(x_i)_{i\ge 1}$ of centered test covariates with covariance $\Lambda_{\mathrm{test}}$ and use labels $y_i=w^\top x_i$. For positive integers $N$ and $M$, let $\Gamma_N=(1+1/N)\Lambda+\operatorname{tr}(\Lambda)I_d/N$, where $I_d$ is the identity. The preconditioned predictor with $N$ training examples per prompt and $M$ test context examples is $\widehat y_{N,M}=x_q^\top\Gamma_N^{-1}M^{-1}\sum_{i=1}^M y_ix_i$. For fixed $N$ it converges almost surely as $M\to\infty$ to $x_q^\top\Gamma_N^{-1}\Lambda_{\mathrm{test}}w$. As $N\to\infty$, this limit tends to $x_q^\top\Lambda^{-1}\Lambda_{\mathrm{test}}w$. In particular, scaling the test covariates by $c>0$ relative to the training law gives $\Lambda_{\mathrm{test}}=c^2\Lambda$ and a limiting prediction of $c^2x_q^\top w$, rather than $x_q^\top w$ when $c\ne 1$ and $x_q^\top w\ne 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Zhang, S. Frei, and P. L. Bartlett, Trained transformers learn linear models in-context, Journal of Machine Learning Research 25(49) (2024), 1–55, Section 4.2, Eq. (17) and the covariate-shift calculation, pp. 13–14. https://jmlr.org/papers/v25/23-1042.html
