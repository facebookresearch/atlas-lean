# Exact quartic risk on the linear-attention block subspace

Let $d,N\ge 1$ be integers and let $\Lambda$ be a real symmetric positive definite $d\times d$ matrix. Draw $x_1,\ldots,x_N,x_q$ independently from $\mathcal N(0,\Lambda)$ and independently draw $w\sim\mathcal N(0,I_d)$, where $I_d$ is the identity. Use context labels $y_i=w^\top x_i$ for $1\le i\le N$, and let $L(A,s)$ be half the expected squared query error against $w^\top x_q$ for single-layer linear attention with normalization $N$ and block-diagonal weights $W^{PV}=\operatorname{diag}(0_{d\times d},s)$ and $W^{KQ}=\operatorname{diag}(A,0)$, where $A\in\mathbb R^{d\times d}$ and $s\in\mathbb R$. Set $\Gamma_N=(1+1/N)\Lambda+\operatorname{tr}(\Lambda)I_d/N$. Then

$$
L(A,s)-L(0,0)=\frac{s^2}{2}\operatorname{tr}(\Gamma_N\Lambda A\Lambda A^\top)-s\operatorname{tr}(\Lambda^2 A^\top).
$$

The reference value is $L(0,0)=\operatorname{tr}(\Lambda)/2$.

## Depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)

## Proof depends on

- [Matrix fourth moment of a centered Gaussian vector](gaussian-matrix-fourth-moment.md)

## Sources

- R. Zhang, S. Frei, and P. L. Bartlett, Trained transformers learn linear models in-context, Journal of Machine Learning Research 25(49) (2024), 1–55, Section 5.2, Eq. (28), p. 21, with the population-risk normalization in Section 3.3, Eq. (8), p. 8. https://jmlr.org/papers/v25/23-1042.html
