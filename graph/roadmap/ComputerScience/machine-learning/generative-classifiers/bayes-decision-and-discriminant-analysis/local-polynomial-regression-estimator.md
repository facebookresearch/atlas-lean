# Local polynomial regression estimator

**Definition (Audibert–Tsybakov, Definition 2.3).** Let $n,d\ge1$ be integers. Given observations $(X_i,Y_i)_{i=1}^n$ with $X_i\in\mathbb R^d$ and $Y_i\in\{0,1\}$, fix an evaluation point $x\in\mathbb R^d$, a nonnegative integer $\ell$, a bandwidth $h>0$, and a nonnegative weight function $K:\mathbb R^d\to[0,\infty)$. Over real-valued polynomials $p:\mathbb R^d\to\mathbb R$ of total degree at most $\ell$, minimize

$$
\sum_{i=1}^n K\!\left(\frac{X_i-x}{h}\right)\bigl(Y_i-p(X_i-x)\bigr)^2.
$$

The order-$\ell$ local polynomial estimate at $x$ is the value $p(0)$ of the unique minimizing polynomial, or $0$ when there is no unique minimizer. The polynomial is evaluated at the origin because the observations were centered at $x$ in the fit.

## Sources

- J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in classifiers*, Annals of Statistics 35(2) (2007), Section 2, Definition 2.3 and equation (2.2), p. 614. <https://doi.org/10.1214/009053606000001217>
