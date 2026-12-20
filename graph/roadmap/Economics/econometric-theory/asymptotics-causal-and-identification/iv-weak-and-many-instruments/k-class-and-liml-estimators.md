# k-class, LIML and Fuller estimators

The k-class indexes single-equation estimators of a linear structural equation with endogenous regressors by one scalar k. Ordinary least squares, two-stage least squares, limited-information maximum likelihood, Nagar's estimator and Fuller's modification are all members.

**Setting.** Consider $y=Y\beta+X\gamma+u$ with $y\in\mathbb R^n$, $Y\in\mathbb R^{n\times g}$ endogenous, $X\in\mathbb R^{n\times r}$ included exogenous, and excluded instruments $Z\in\mathbb R^{n\times L}$ with $L\ge g$. Let $\bar Z=[X,Z]$ have full column rank $r+L<n$. For a full-column-rank $A$ put $P_A=A(A'A)^{-1}A'$ and $M_A=I_n-P_A$, and set $\tilde y=M_Xy$, $\tilde Y=M_XY$.

**Definition (k-class).** For a scalar $k$ such that $\tilde Y'(I_n-kM_{\bar Z})\tilde Y$ is nonsingular, the k-class estimator is

$$
\hat\beta(k)=\bigl[\tilde Y'(I_n-kM_{\bar Z})\tilde Y\bigr]^{-1}\tilde Y'(I_n-kM_{\bar Z})\tilde y .
$$

**Members.**

- $k=0$ gives OLS and $k=1$ gives two-stage least squares, since $I_n-M_{\bar Z}=P_{\bar Z}$.
- LIML takes $k=\hat\kappa_{\mathrm{LIML}}$, the smallest root of $\det(W'M_XW-\kappa\,W'M_{\bar Z}W)=0$ with $W=[y,Y]$, assuming $W'M_{\bar Z}W$ is positive definite; then $\hat\kappa_{\mathrm{LIML}}\ge1$.
- Nagar's estimator takes $k=1+(L-g-1)/n$.
- Fuller's estimator takes $k=\hat\kappa_{\mathrm{LIML}}-c/(n-r-L)$ for a fixed constant $c>0$.

**Conventions.** $L-g$ is the degree of overidentification. Partialling out $X$ leaves $\hat\beta(k)$ unchanged because $M_{\bar Z}M_X=M_{\bar Z}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. W. Anderson, H. Rubin (1949). [Estimation of the Parameters of a Single Equation in a Complete System of Stochastic Equations](https://doi.org/10.1214/aoms/1177730090). *The Annals of Mathematical Statistics* 20, 46-63.
- A. L. Nagar (1959). [The Bias and Moment Matrix of the General k-Class Estimators of the Parameters in Simultaneous Equations](https://doi.org/10.2307/1909352). *Econometrica* 27, 575.
