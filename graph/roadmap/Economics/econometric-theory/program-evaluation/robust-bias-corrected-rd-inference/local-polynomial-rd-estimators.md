# Local polynomial estimators at a regression-discontinuity cutoff

Let $(Y_i, X_i)$, $i = 1, \dots, n$, be real data, with cutoff $0$. Let $k : [0, \kappa] \to \mathbb R$ be a bounded nonnegative function for some $\kappa > 0$, put $K(u) = k(-u)\, \mathbf 1(u < 0) + k(u)\, \mathbf 1(u \ge 0)$ (with $k = 0$ outside $[0, \kappa]$), and for a bandwidth $h > 0$ put $K_h(u) = K(u / h) / h$. For an integer $p \ge 0$ let $r_p(x) = (1, x, \dots, x^p)'$. For integers $0\le j<m$, write $e_{j,m}$ for the $(j+1)$-st standard basis vector of $\mathbb R^m$. Thus $e_{j,m}'$ selects the coefficient of $x^j$ from a fit with $m$ coefficients. We abbreviate $e_{j,m}$ to $e_j$ when the vector or matrix it multiplies determines $m$.

The *$p$-th order local polynomial estimators* from the right and from the left of the cutoff are

$$
\hat\beta_{+,p}(h) = \arg\min_{\beta \in \mathbb R^{p + 1}} \sum_{i=1}^n \mathbf 1(X_i \ge 0)\, \bigl(Y_i - r_p(X_i)'\beta\bigr)^2 K_h(X_i),
\qquad
\hat\beta_{-,p}(h) = \arg\min_{\beta \in \mathbb R^{p + 1}} \sum_{i=1}^n \mathbf 1(X_i < 0)\, \bigl(Y_i - r_p(X_i)'\beta\bigr)^2 K_h(X_i),
$$

defined when the minimizer is unique, and $\hat\mu^{(\nu)}_{\pm,p}(h) = \nu!\, e_{\nu,p+1}' \hat\beta_{\pm,p}(h)$ for integers $0\le\nu\le p$, with $\hat\mu_{\pm,p}(h) = \hat\mu^{(0)}_{\pm,p}(h)$.

To specify the population target, suppose the observations are a random sample from the law of a pair $(Y,X)$ of real random variables with $\mathbb E[|Y|]<\infty$. Fix a version of the regression function $\mu(x)=\mathbb E[Y\mid X=x]$. For $\nu\ge 1$, assume that $\mu$ is $\nu$ times differentiable on each of $(-\delta,0)$ and $(0,\delta)$ for some $\delta>0$. Set $\mu^{(0)}=\mu$. When both one-sided limits are finite, define

$$
\tau_\nu=\lim_{x\downarrow 0}\mu^{(\nu)}(x)-\lim_{x\uparrow 0}\mu^{(\nu)}(x).
$$

Thus $\tau_0$ is the jump in the regression function and $\tau_1$ is the jump in its slope. The local polynomial estimator of $\tau_\nu$ based on degree $p$ is

$$
\hat\tau_{\nu,p}(h) = \hat\mu^{(\nu)}_{+,p}(h) - \hat\mu^{(\nu)}_{-,p}(h).
$$

The sharp RD estimator is $\hat\tau_{\mathrm{SRD}}(h) = \hat\tau_{0,1}(h)$, the difference of the intercepts of local-linear fits on the two sides. It estimates the level jump $\tau_{\mathrm{SRD}}=\tau_0$, which [equals the average treatment effect at the cutoff](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/regression-discontinuity-designs/sharp-rd-identification.md) under continuity of the two potential-outcome regression functions.

For the bias constants, let $W_\pm(h)$ be the $n \times n$ diagonal matrices with entries $\mathbf 1(X_i \ge 0) K_h(X_i)$ and $\mathbf 1(X_i < 0) K_h(X_i)$, let $X_p(h)$ be the $n \times (p + 1)$ matrix with rows $r_p(X_i / h)'$, and let $S_q(h)$ be the vector with entries $(X_i / h)^q$. Put

$$
\Gamma_{\pm,p}(h) = X_p(h)' W_\pm(h) X_p(h) / n, \qquad \vartheta_{\pm,p,q}(h) = X_p(h)' W_\pm(h) S_q(h) / n,
$$

and, when $\Gamma_{\pm,p}(h)$ is invertible,

$$
B_{\pm,\nu,p,r}(h) = \nu!\, e_{\nu,p+1}' \Gamma_{\pm,p}(h)^{-1} \vartheta_{\pm,p,r}(h).
$$

For $\nu = 0$ and orders $p < q$, the *bias-corrected estimator* with main bandwidth $h>0$ and pilot bandwidth $b>0$ is

$$
\hat\tau^{\mathrm{bc}}_{0,p,q}(h, b) = \hat\tau_{0,p}(h) - h^{p + 1} \Bigl[ \bigl(e_{p+1,q+1}' \hat\beta_{+,q}(b)\bigr) B_{+,0,p,p+1}(h) - \bigl(e_{p+1,q+1}' \hat\beta_{-,q}(b)\bigr) B_{-,0,p,p+1}(h) \Bigr],
$$

where the pilot fit has $q+1$ coefficients. Since $p+1\le q$, $e_{p+1,q+1}' \hat\beta_{\pm,q}(b)$ is the fitted coefficient of $x^{p+1}$. For $(p, q) = (1, 2)$ this is

$$
\hat\tau^{\mathrm{bc}}_{\mathrm{SRD}}(h, b) = \hat\tau_{\mathrm{SRD}}(h) - h^2 \hat B_{\mathrm{SRD}}(h, b),
$$

which subtracts the local-quadratic estimates of the second derivatives, weighted by the bias constants of the local-linear fit.

The bias correction displayed here applies to the jump in levels ($\nu=0$). Appendix A.2 also treats jumps in derivatives.

## Depends on

- [Identification in the sharp regression-discontinuity design](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/regression-discontinuity-designs/sharp-rd-identification.md)

## Proof depends on

None: this page defines objects.

## Sources

- S. Calonico, M. D. Cattaneo and R. Titiunik, "Robust nonparametric confidence intervals for regression-discontinuity designs", *Econometrica* 82(6):2295–2326, 2014, [doi:10.3982/ECTA11757](https://doi.org/10.3982/ECTA11757), §2, pp. 2298–2302, for the sharp design, one-sided limits, kernel and local-linear fit, and [Appendices A.1–A.2, pp. 2318–2320](https://rdpackages.github.io/references/Calonico-Cattaneo-Titiunik_2014_ECMA.pdf#page=24), for the coefficient vectors, $\tau_\nu$, Lemma A.1(B) and the pilot fit.
