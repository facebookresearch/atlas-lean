# Exact test risk of the preconditioned predictor under task shift

Let $d,N,M\ge 1$ be integers, let $\Lambda$ be a real symmetric positive definite $d\times d$ matrix, and set $\Gamma_N=(1+1/N)\Lambda+\operatorname{tr}(\Lambda)I_d/N$, where $I_d$ is the identity. For a fixed test task, draw the $M$ context pairs $(X_i,Y_i)$ and the query pair $(X_q,Y_q)$ independently from the same law on $\mathbb R^d\times\mathbb R$. Assume $X_q\sim\mathcal N(0,\Lambda)$, $\mathbb E[Y_q^2]<\infty$, and $\mathbb E[Y_q^2 X_q^\top X_q]<\infty$. Put $m=\mathbb E[Y_qX_q]$, $\Sigma=\mathbb E[(Y_qX_q-m)(Y_qX_q-m)^\top]$, $a=\Lambda^{-1}m$, and $b=\Gamma_N^{-1}m$. The preconditioned predictor $\widehat Y=X_q^\top\Gamma_N^{-1}M^{-1}\sum_{i=1}^M Y_iX_i$ satisfies

$$
\mathbb E[(\widehat Y-Y_q)^2]=\min_{v\in\mathbb R^d}\mathbb E[(v^\top X_q-Y_q)^2]+\frac{1}{M}\operatorname{tr}(\Sigma\Gamma_N^{-2}\Lambda)+(b-a)^\top\Lambda(b-a).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Zhang, S. Frei, and P. L. Bartlett, Trained transformers learn linear models in-context, Journal of Machine Learning Research 25(49) (2024), 1–55, Theorem 5, Eq. (16), p. 11, and Appendix B, pp. 39–41, especially Eqs. (47)–(48) and terms II and III. https://jmlr.org/papers/v25/23-1042.html
