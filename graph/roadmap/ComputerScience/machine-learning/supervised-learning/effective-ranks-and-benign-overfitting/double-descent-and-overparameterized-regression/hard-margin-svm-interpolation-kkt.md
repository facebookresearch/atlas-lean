# A positive dual certificate for hard-margin SVM interpolation

Let $n,d$ be integers with $1\le n\le d$, let $X\in\mathbb R^{n\times d}$ have full row rank, and let $y\in\{-1,1\}^n$. Write $D_y=\operatorname{diag}(y_1,\ldots,y_n)$ and let $\mathbf 1_n$ denote the vector of $n$ ones. The hard-margin SVM without an intercept minimizes $\tfrac12\|w\|_2^2$ over $D_yXw\ge\mathbf 1_n$, with the inequality interpreted coordinatewise and $\|\cdot\|_2$ the Euclidean norm. Set $w_0=X^\top(XX^\top)^{-1}y$ and $\mu=D_y(XX^\top)^{-1}y$. If $\mu_i>0$ for every $1\le i\le n$, then $w_0$ and $\mu$ satisfy the primal and dual optimality conditions: $D_yXw_0=\mathbf 1_n$, $\mu\ge 0$, $w_0=X^\top D_y\mu$, and $\mu_i((D_yXw_0)_i-1)=0$ for every $i$. Thus the unique hard-margin SVM solution is the minimum-Euclidean-norm solution of $Xw=y$, and every training constraint is active with a positive multiplier.

## Depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

None.

## Sources

- V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu, and A. Sahai, Classification vs regression in overparameterized regimes: Does the loss function matter?, Journal of Machine Learning Research 22(222) (2021), published version https://jmlr.org/papers/v22/20-603.html, Appendix C.1, pp. 34–35, dual formulation and equation (29).
