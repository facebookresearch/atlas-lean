# Hall-Horowitz optimal convergence rates for nonparametric IV

For nonparametric instrumental-variables regression, a Tikhonov-regularized kernel estimator attains the minimax L2 convergence rate over classes defined by polynomial eigenvalue decay of the instrument operator and smoothness in its eigenbasis, so the rate reflects both smoothness and ill-posedness.

**Setting.** Let $(Y,X,W)$ satisfy $Y=g(X)+U$ with $E[U\mid W]=0$, where $X,W\in[0,1]$ have joint density $f_{XW}$. Define the operator $T$ on $L^2[0,1]$ by $(T\psi)(x)=\int_0^1t(x,z)\psi(z)\,dz$ with $t(x,z)=\int_0^1f_{XW}(x,w)f_{XW}(z,w)\,dw$, and assume $T$ is injective with eigenvalues $\lambda_j$ and orthonormal eigenfunctions $\phi_j$. For constants $C>0$, $a>1$ and $b>1/2$, the class $\mathcal G$ consists of $g=\sum_jb_j\phi_j$ with

$$
C^{-1}j^{-a}\le\lambda_j\le Cj^{-a},\qquad |b_j|\le Cj^{-b},
$$

Assume i.i.d. sampling, $b-1/2\le a<2b$, uniformly bounded $E[Y^2\mid W]$ and $E[Y^2\mid X,W]$, and the bounded density derivatives and bandwidth/kernel conditions A.2, A.4 and A.5 of Hall and Horowitz (2005, §4.1). If $d_{jk}$ are the coefficients of $f_{XW}$ in the tensor basis $\phi_j\otimes\phi_k$, require $\sum_k|d_{jk}|\le Cj^{-a/2}$ as in A.3. The uniform upper bound is over joint laws meeting these conditions, and the minimax lower bound is for the corresponding distribution class in Theorem 4.2.

**Theorem (Hall and Horowitz 2005).** With kernel estimators of $f_{XW}$ of suitable order and Tikhonov regularization parameter of order $n^{-a/(2b+a)}$, the estimator $\hat g$ satisfies

$$
\sup_{g\in\mathcal G}E\int_0^1(\hat g-g)^2=O\bigl(n^{-(2b-1)/(2b+a)}\bigr),
$$

and no estimator achieves a faster rate uniformly over $\mathcal G$, so this rate is minimax optimal.

## Expansion

- Write $g$ as the solution of the Fredholm equation $Tg=E[Yf_{XW}(x,W)]$ and form a kernel estimator of both sides.
- Bound the regularization bias in the eigenbasis using the decay of $\lambda_j$ and $b_j$.
- Bound the stochastic error of the regularized inverse and balance it with the bias to choose the regularization parameter.
- Construct a finite family of hard alternatives in the eigenbasis and apply a minimax lower-bound argument.

## Depends on

- [Nonparametric instrumental variable regression and its normal-equation operator](../../nonparametric-instrumental-variables/ill-posed-inverse-problem-of-nonparametric-iv/nonparametric-iv-model.md)

## Proof depends on

- [Identification of nonparametric IV regression through a Fredholm equation of the first kind](../../nonparametric-instrumental-variables/ill-posed-inverse-problem-of-nonparametric-iv/identification-through-the-normal-equation-operator.md)

## Sources

- P. Hall, J. L. Horowitz (2005). [Nonparametric methods for inference in the presence of instrumental variables](https://doi.org/10.1214/009053605000000714). *The Annals of Statistics* 33, 2904-2929.
