# Xue-Miao-Wu theorem: Runge-Kutta solution errors of order o(n^{-1/2}) leave the root-n asymptotics of ODE least squares unchanged

When an ODE model is fitted by nonlinear least squares using a Runge-Kutta solution, the parameter estimate has the same root-n asymptotic normal law as with exact solutions provided the solver's global error is of smaller order than n to the minus one half.

Let $x'(t)=F(x(t),\theta)$, $x(t_0)=\xi$ known, on $[t_0,T]$ with $\theta$ in a compact set $\Theta\subset\mathbb R^p$, true value $\theta_0$ interior, and $F$ of class $C^{q+1}$. Observations are $y_j=x(t_j;\theta_0)+\varepsilon_j$, $j=1,\dots,n$, with independent and identically distributed errors of mean zero and finite variance $\sigma^2>0$, and design points whose empirical distribution converges to a measure $\mu$ on $[t_0,T]$. Assume identifiability ($x(\cdot;\theta)=x(\cdot;\theta_0)$ $\mu$-a.e. implies $\theta=\theta_0$) and nonsingularity of $M=\int\partial_\theta x^{\top}\partial_\theta x\,d\mu$ at $\theta_0$. Let $x_h(t;\theta)$ be an explicit Runge-Kutta solution of order $q$ with step $h$, interpolated to the design points with error of the same order, so that $x_h-x$ and $\partial_\theta x_h-\partial_\theta x$ are $O(h^{q})$ uniformly on $\Theta\times[t_0,T]$, and let $\hat\theta_h$ minimize the normalized criterion $Q_{n,h}(\theta)=n^{-1}\sum_j|y_j-x_h(t_j;\theta)|^2$, and $Q_n$ the same criterion with exact solutions.

**Theorem (Xue, Miao and Wu, 2010).** Under the hypotheses above, if $h=h_n$ satisfies $h_n^{q}=o(n^{-1/2})$, then $\hat\theta_{h_n}$ is consistent and:

$$
\sqrt n\,\bigl(\hat\theta_{h_n}-\theta_0\bigr)\ \xrightarrow{d}\ \mathcal N\bigl(0,\sigma^{2}M^{-1}\bigr),
$$

which is the limit law of the least-squares estimator based on exact solutions. Indeed $\sup_\Theta|Q_{n,h}-Q_n|$ and $\sup_\Theta\|\nabla Q_{n,h}-\nabla Q_n\|$ are $O_P(h_n^{q})=o_P(n^{-1/2})$, so the solver changes the normalized score at the root by a negligible amount, while the i.i.d. errors give the central limit theorem for $n^{-1/2}\sum_j\varepsilon_j\,\partial_\theta x(t_j;\theta_0)$ by Lindeberg's condition for bounded regressors. Independence with a common variance alone is not enough. Identifiability and nonsingular $M$ are genuine hypotheses, since for $F\equiv0$ the criterion does not depend on $\theta$; the source extends the result to time-varying coefficients estimated by B-spline sieves.

## Depends on

None.

## Proof depends on

- [Explicit Runge–Kutta method](../../../../Analysis/numerical-analysis/runge-kutta-methods/explicit-rk.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Tendsto In Distribution multivariate clt](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-multivariate-clt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonlinear least squares for ODE parameters; identifiability and the information matrix M.
2. Global error of explicit Runge-Kutta schemes for the solution and its parameter sensitivities (Gronwall bounds).
3. Uniform perturbation of the criterion and its gradient by the solver error; consistency.
4. Asymptotic normality via a Taylor expansion of the perturbed score.

## Sources

- [H. Xue, H. Miao and H. Wu, *Sieve estimation of constant and time-varying coefficients in nonlinear ordinary differential equation models by considering both numerical error and measurement error*, Annals of Statistics 38(4) (2010), 2351-2387.](https://doi.org/10.1214/09-AOS784)
