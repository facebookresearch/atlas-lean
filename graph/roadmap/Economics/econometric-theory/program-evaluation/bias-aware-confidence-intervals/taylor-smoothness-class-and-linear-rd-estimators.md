# Taylor smoothness classes and linear estimators in a regression-discontinuity model

Fix an integer $p \ge 1$ and a constant $C \ge 0$. For $X = [0, \infty)$ or $X = (-\infty, 0]$, let $\mathcal F_{T,p}(C; X)$ be the set of functions $g : X \to \mathbb R$ that are $p - 1$ times differentiable at $0$ (one-sided, from within $X$; no condition when $p = 1$) and satisfy

$$
\Bigl| g(x) - \sum_{j=0}^{p-1} \frac{g^{(j)}(0)}{j!}\, x^j \Bigr| \le C |x|^p \qquad \text{for all } x \in X.
$$

The *regression-discontinuity class* $\mathcal F_{\mathrm{RDT},p}(C)$ consists of the functions $f : \mathbb R \to \mathbb R$ with $f(x) = g_+(x)$ for $x \ge 0$ and $f(x) = g_-(x)$ for $x < 0$, for some $g_+ \in \mathcal F_{T,p}(C; [0, \infty))$ and $g_- \in \mathcal F_{T,p}(C; (-\infty, 0])$; for such $f$, the *jump* is $Lf = g_+(0) - g_-(0)$. Since the bound at $x$ forces $g_-(x) \to g_-(0)$ as $x \uparrow 0$, $Lf = f(0) - \lim_{x \uparrow 0} f(x)$ does not depend on the choice of $g_-$. A function in $\mathcal F_{\mathrm{RDT},p}(0)$ is a *piecewise polynomial*: a polynomial of degree at most $p - 1$ on each side of $0$.

In the *RD model*, the running variable values $x_1, \dots, x_n$ are fixed, and $y_i = f(x_i) + u_i$ with $f \in \mathcal F_{\mathrm{RDT},p}(C)$ and independent errors $u_i \sim N(0, \sigma^2(x_i))$, $\sigma^2$ known. A *linear estimator* with weight function $w : \mathbb R \to \mathbb R$ is $\hat L = \sum_{i=1}^n w(x_i)\, y_i$; the source writes $w(x) = w_+(x) - w_-(x)$ with $w_+$ vanishing on $(-\infty, 0)$ and $w_-$ on $[0, \infty)$. Its *bias* at $f$ is $\mathrm{bias}_f(\hat L) = E_f \hat L - Lf = \sum_i w(x_i) f(x_i) - Lf$, its *worst-case bias* over a class $\mathcal G$ is

$$
\overline{\mathrm{bias}}_{\mathcal G}(\hat L) = \sup_{f \in \mathcal G} \mathrm{bias}_f(\hat L),
$$

and its *least bias* is

$$
\underline{\mathrm{bias}}_{\mathcal G}(\hat L) = \inf_{f \in \mathcal G} \mathrm{bias}_f(\hat L).
$$

As a sum of independent normal variables, $\hat L$ is normal with mean $Lf + \mathrm{bias}_f(\hat L)$ and variance $\mathrm{sd}(\hat L)^2 = \sum_i w(x_i)^2 \sigma^2(x_i)$, which does not depend on $f$.

## Depends on

None.

## Proof depends on

None: this page defines objects; the remark on $Lf$ is verified on the page.

## Sources

- T. B. Armstrong and M. Kolesár, "Optimal inference in a class of regression models", *Econometrica* 86(2):655–683, 2018, <https://doi.org/10.3982/ECTA14434>: Section 2 (model (1), the classes $\mathcal F_{T,p}(C; X)$ and $\mathcal F_{\mathrm{RDT},p}(C)$, linear estimators (10)) and Section 3.2 (bias notation).
