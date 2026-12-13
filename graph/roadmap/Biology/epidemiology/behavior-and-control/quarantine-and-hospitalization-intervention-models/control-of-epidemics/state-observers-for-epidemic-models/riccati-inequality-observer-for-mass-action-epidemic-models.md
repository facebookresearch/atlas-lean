# Riccati-inequality observer for mass-action epidemic models

Consider the system

$$ \dot x = A x + G f(Hx), \qquad y = C x, $$

with state $x(t) \in \mathbb R^{n_x}$, measured output $y \in \mathbb R^{n_y}$, real matrices $A \in \mathbb R^{n_x\times n_x}$, $G \in \mathbb R^{n_x\times n_f}$, $H \in \mathbb R^{k\times n_x}$, $C \in \mathbb R^{n_y\times n_x}$, and any map $f : \mathbb R^k \to \mathbb R^{n_f}$. Write $\|a\|^2 = a^{\top} a$ and $\|a\|_V^2 = a^{\top} V a$ for a square matrix $V$; for a square matrix $Y$, $Y \prec 0$ means that $-Y$ is symmetric positive definite and $Y \preceq 0$ that $-Y$ is symmetric positive semidefinite.

**Observer.** With gains $J, L \in \mathbb R^{n_x\times n_y}$ and $K \in \mathbb R^{k\times n_y}$, set $M = A - LCA - JC$, $N = I - LC$ and the [observer field](../../field-3.md)

$$ \dot z = M z + (ML + J) y + N G f(v), \qquad v = H\hat x + K(y - C\hat x), \qquad \hat x = z + L y, $$

with the [estimate](../../estimate.md) $\hat x$ and the [argument](../../observer-argument.md) $v$ at which the nonlinearity is evaluated.

Let $x$ be a solution of the system on $[0, \infty)$, $z$ a solution of the observer on $[0, \infty)$ with $y = Cx$, and $e = x - \hat x$. Then $\dot e = M e + NG\,[f(Hx) - f(v)]$ on $[0, \infty)$.

For all $x, z \in \mathbb R^{n_x}$, with $y = Cx$, $\hat x = z + Ly$ and $v = H\hat x + K(y - C\hat x)$, we have $Hx - v = (H - KC)(x - \hat x)$. Let moreover $\mathcal X \subseteq \mathbb R^{n_x}$, $\ell \in \mathbb R$, $x \in \mathcal X$ and $v = H\xi$ for some $\xi \in \mathcal X$. If $\|f(Ha) - f(Hb)\|^2 \le \ell^2 \|H(a - b)\|^2$ for all $a, b \in \mathcal X$, then $\|f(Hx) - f(v)\|^2 \le \ell^2 \|(H - KC)(x - \hat x)\|^2$. Likewise, for square matrices $V$ and $W$, if $\|f(Ha) - f(Hb)\|_V^2 \le \|H(a - b)\|_W^2$ for all $a, b \in \mathcal X$, then $\|f(Hx) - f(v)\|_V^2 \le \|(H - KC)(x - \hat x)\|_W^2$. In particular, these hold at each time $t$ along solutions, with $e(t) = x(t) - \hat x(t)$.

**Theorem (Lipschitz criterion).** Let $\ell \in \mathbb R$, $P \succ 0$ and gains $J, L, K$ satisfy the [algebraic Riccati inequality](../../riccati-matrix.md)

$$ M^{\top} P + P M + P N G G^{\top} N^{\top} P + \ell^2 (H - KC)^{\top}(H - KC) \prec 0 . $$

If $\|f(Hx(t)) - f(v(t))\|^2 \le \ell^2 \|(H - KC) e(t)\|^2$ for all $t \ge 0$ (the source's property (13)), then $e(t) \to 0$ as $t \to \infty$. For $\ell > 0$, $P \succ 0$, any $K$ and any $R, S \in \mathbb R^{n_x\times n_y}$, the Riccati inequality with $J = P^{-1} S$ and $L = P^{-1} R$ holds if and only if some $Q \succ 0$ satisfies the linear matrix inequalities

$$ \begin{pmatrix} \operatorname{sym}(PA - RCA - SC) + Q & (P - RC) G \\ G^{\top}(P - RC)^{\top} & -I \end{pmatrix} \prec 0, \qquad \begin{pmatrix} -Q & (H - KC)^{\top} \\ H - KC & -\ell^{-2} I \end{pmatrix} \preceq 0, $$

with $\operatorname{sym}(X) = X + X^{\top}$. Hence, for $\ell > 0$, some $P \succ 0$ and gains $J, L, K$ satisfy the Riccati inequality if and only if some $P, Q \succ 0$, $K$ and $R, S$ satisfy these linear matrix inequalities.

**Theorem (generalized Lipschitz criterion).** Let $V, W \succ 0$, and let $P \succ 0$ and gains $J, L, K$ satisfy

$$ M^{\top} P + P M + P N G V^{-1} G^{\top} N^{\top} P + (H - KC)^{\top} W (H - KC) \prec 0 . $$

If $\|f(Hx(t)) - f(v(t))\|_V^2 \le \|(H - KC)e(t)\|_W^2$ for all $t \ge 0$, then $e(t) \to 0$ as $t \to \infty$. The two equivalences of the Lipschitz criterion hold for this inequality, for every $P \succ 0$ and in the feasibility form, with $-I$ replaced by $-V$ and $-\ell^{-2} I$ by $-W^{-1}$.

## Remarks

The source's claims beyond the statement above. On the systems it covers: "All the epidemic models mentioned above belong to a specific class of nonlinear systems described by $\dot x = Ax + Gf(Hx)$, $y = Cx$ (1)", and "The nonlinearity $f : \mathcal X \to \mathbb R^{n_f}$ is of polynomial type; therefore, it is continuously differentiable and Lipschitz continuous on a bounded domain $\mathcal X$." (Section II-A).

Its Theorem 1 holds "Subject to the Lipschitz property (13)" (Section V-A), (13) being the bound $\|\tilde{f}\|\leq\ell\|(H-KC)e\|$ with $\tilde{f}=f(Hx)-f(H\hat{x}+K(y-C\hat{x}))$ (Section IV-B). Its Theorems 1 and 3 conclude "then the error dynamics (16) is asymptotically stable", (16) being the equation for $\dot e$ above (Section V).

Its proof of Theorem 3 reads "By using Lemma 2 in (18), it is straightforward to see that $\dot{V}<0$ if (22) holds", where its Lemma 2 states $2\xi^{\top}\Gamma^{\top}\tilde{f}\leq\|\Gamma\xi\|_{V^{-1}}^{2}+\|\xi\|_{W}^{2}$ for $\xi=H(x-\hat{x})$, $\tilde{f}=f(Hx)-f(H\hat{x})$ and $x,\hat{x}\in\mathcal{X}$, and (18) is $\dot V=e^{\top}(M^{\top}P+PM)e+2e^{\top}PNG\tilde{f}$ with $\tilde{f}=f(Hx)-f(H\hat{x}+K(y-C\hat{x}))$ (Section V).

## Sources

- M. U. B. Niazi and K. H. Johansson, *Observer Design for the State Estimation of Epidemic Processes*, arXiv:2207.11977 (2022), Section "Proposed Observer Design", Theorems 1 and 3, Corollaries 1.1 and 3.1, Lemma 2. <https://doi.org/10.48550/arXiv.2207.11977> Published version: 2022 IEEE 61st Conference on Decision and Control (CDC) (2022) 4325–4332, <https://doi.org/10.1109/cdc51059.2022.9993275>.
