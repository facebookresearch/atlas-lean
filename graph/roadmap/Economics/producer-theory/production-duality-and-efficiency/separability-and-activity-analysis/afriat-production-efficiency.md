# Afriat nonparametric production frontier

Finite input-output data lie on some concave nondecreasing production function exactly when Afriat's linear inequalities have a solution, and then the pointwise minimal such frontier, on the input bundles that dominate a convex combination of the observed ones, is the variable-returns envelope of the data, against which output efficiency is measured.

**Setting.** Observations $(x^t,y^t)\in\mathbb{R}^n_+\times\mathbb{R}_+$, $t=1,\dots,T$ with $T\ge1$. For $x$ in $D=\{x:x\ge\sum_t\mu_tx^t,\ \mu\ge 0,\ \sum_t\mu_t=1\}$ define

$$
f_{\min}(x)=\max\Big\{\sum_t\mu_ty^t:\sum_t\mu_tx^t\le x,\ \mu\ge 0,\ \sum_t\mu_t=1\Big\}.
$$

**Theorem (Afriat 1972).** The following are equivalent:

1. there is a concave nondecreasing $f:\mathbb{R}^n_+\to\mathbb{R}$ with $f(x^t)=y^t$ for all $t$;
2. there are $\lambda^t\in\mathbb{R}^n_+$ with

    $$
    y^s\le y^t+\lambda^t\cdot(x^s-x^t)\quad\text{for all }s,t;
    $$

3. $f_{\min}(x^t)=y^t$ for all $t$.

In general $f_{\min}(x^t)\ge y^t$. For each $t$ with $y^t>0$, $E_t=y^t/f_{\min}(x^t)\in(0,1]$ equals one exactly when $f_{\min}(x^t)=y^t$. The equivalent conditions hold iff every positive-output observation has $E_t=1$ and every zero-output observation has $f_{\min}(x^t)=0$.

**Proof.** (2) to (1): $f(x)=\min_t\{y^t+\lambda^t\cdot(x-x^t)\}$ is concave, nondecreasing and interpolates the data. (1) to (3): any such $f$ satisfies $f\ge f_{\min}$ on $D$ by concavity and monotonicity, while $\mu=e_t$ gives $f_{\min}(x^t)\ge y^t$. (3) to (2): linear programming duality for the program defining $f_{\min}(x^t)$ yields $\lambda^t\ge 0$ and an intercept giving the inequalities.

## Depends on

- [Linear activity analysis and DEA technology](activity-analysis-dea-technology.md)

## Proof depends on

- [Varian weak axiom of profit maximization](varian-weak-axiom-profit-max.md)

## Sources

- Afriat (1972), Efficiency estimation of production functions, International Economic Review 13(3), 568-598 (cited from the original journal; no verified DOI).
- Related verified record: Varian (1984), The nonparametric approach to production analysis, Econometrica 52(3), 579-597: [doi:10.2307/1913466](https://doi.org/10.2307/1913466)
- Related verified record: Farrell (1957), The measurement of productive efficiency, Journal of the Royal Statistical Society Series A 120(3), 253-290: [doi:10.2307/2343100](https://doi.org/10.2307/2343100)
