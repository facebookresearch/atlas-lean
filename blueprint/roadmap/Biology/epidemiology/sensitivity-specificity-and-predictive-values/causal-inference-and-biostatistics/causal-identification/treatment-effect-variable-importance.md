# Treatment-effect variable importance measures

Let $Z = (Y, A, X)$ with outcome $Y \in \mathbb R$, binary treatment $A$ and covariates $X \in \mathbb R^p$, and square-integrable potential outcomes $Y^1, Y^0$, on a standard Borel probability space. Assume consistency ($Y = Y^1$ where $A = 1$ and $Y = Y^0$ elsewhere, almost surely), conditional exchangeability ($Y^a \perp A \mid X$) and positivity ($0 < \pi(X) < 1$ a.s., $\pi(x) = P(A = 1 \mid X = x)$), with square-integrable outcomes. Then the CATE $\tau(x) = E(Y^1 - Y^0 \mid X = x) = \mu(1, x) - \mu(0, x)$, $\mu(a, x) = E(Y \mid A = a, X = x)$, is identified. For $s \subseteq \{1, \dots, p\}$ let $\tau_s(x) = E(Y^1 - Y^0 \mid X_{-s} = x_{-s}) = E\{\tau(X) \mid X_{-s} = x_{-s}\}$.

1. For every square-integrable $f$, the mean squared error of predicting the individual effect decomposes as

$$L\{f\} := E[\{Y^1 - Y^0 - f(X)\}^2] = E[\{\tau(X) - f(X)\}^2] + E\{\mathrm{var}(Y^1 - Y^0 \mid X)\},$$

and the second term does not depend on $f$.
2. The TE-VIM $\Theta_s = L\{\tau_s\} - L\{\tau\}$ of $X_s$ ([its definition](te-vim.md)) satisfies

$$\Theta_s = E[\{\tau(X) - \tau_s(X)\}^2] = \mathrm{var}\{\tau(X)\} - \mathrm{var}\{\tau_s(X)\} \ \ge 0,$$

and is identified: $\Theta_s = \mathrm{var}\{\mu(1, X) - \mu(0, X)\} - \mathrm{var}\bigl[E\{\mu(1, X) - \mu(0, X) \mid X_{-s}\}\bigr]$. Moreover $\Theta_{\{1,\dots,p\}} = \mathrm{var}\{\tau(X)\}$. For the scaled share $\Psi_s$ ([its definition](te-vimscaled.md)): when $\mathrm{var}\{\tau(X)\} > 0$, $\Psi_s = \Theta_s / \mathrm{var}\{\tau(X)\}$ is defined and lies in $[0, 1]$; when $\mathrm{var}\{\tau(X)\} = 0$, $\Psi_s$ is undefined and $\Theta_s = 0$.
3. With the doubly robust pseudo-outcome, the [AIPW score](../../../../../Probability/causal-inference/aipw-score-and-identifying-assumptions/aipw-score.md)

$$\varphi(Z) = \mu(1, X) - \mu(0, X) + \frac{\mathbf 1\{A = 1\}\{Y - \mu(1, X)\}}{\pi(X)} - \frac{\mathbf 1\{A = 0\}\{Y - \mu(0, X)\}}{1 - \pi(X)},$$

one has $E\{\varphi(Z) \mid X\} = \tau(X)$ and $E\{\varphi(Z) \mid X_{-s}\} = \tau_s(X)$, so $\tau$ and $\tau_s$ can be learned by regressing $\varphi$ on $X$ and $X_{-s}$.

## Expansion

(1) Write $Y^1 - Y^0 - f = (Y^1 - Y^0 - \tau) + (\tau - f)$; the cross term vanishes after conditioning on $X$. (2) Apply (1) with $f = \tau_s$ and $f = \tau$; since $\tau_s = E(\tau \mid X_{-s})$, $E[(\tau - \tau_s)\tau_s] = 0$, giving the variance difference. (3) Conditionally on $X$, $E[(A - \pi)(Y - \mu(A, X)) \mid X] = 0$ term by term in $A \in \{0, 1\}$, so only $\mu(1, X) - \mu(0, X)$ survives.

## Informally uses

- [Te VIM](te-vim.md)
- [Te VIMscaled](te-vimscaled.md)
- [Cate RV](cate-rv.md)
- [Cate Sub RV](cate-sub-rv.md)
- [Pred Risk](pred-risk.md)
- [AIPW score](../../../../../Probability/causal-inference/aipw-score-and-identifying-assumptions/aipw-score.md)
- [Observed](../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/observed.md)

## Sources

- O. Hines, K. Diaz-Ordaz and S. Vansteelandt, "Variable importance measures for heterogeneous causal effects", *Biometrics* 81(4) (2025), ujaf140, <https://doi.org/10.1093/biomtc/ujaf140> (PMC7618827). Section 1 (decomposition of $L\{f\}$ and definition of $\Theta_s$), Section 2 (identification, DR-learner identities).
