# Fixation probability under weak frequency-dependent selection

**Setting.** Let $\sigma : [0,1] \to \mathbb R_+$ be continuously differentiable and $\psi : [0,1] \to \mathbb R$ such that $\mu := \psi\,\sigma^2$ is bounded. For $\alpha \in \mathbb R$ let $X$ solve

$$dX = \alpha\,\mu(X)\,dt + \sigma(X)\,dW, \qquad X_0 = x \in (0,1),$$

up to $T = T_0 \wedge T_1$, the first hitting time of $\{0,1\}$. The main case is the Wright–Fisher diffusion with frequency-dependent selection, $\sigma^2(y) = y(1-y)$, where $\alpha\psi(y)$ is the fitness advantage of the focal type at frequency $y$.

**Theorem (Theorem 1).** As $\alpha \to 0$,

$$\frac{1}{2\alpha}\Big(\mathbf P^\alpha_x(T_1 < T_0) - x\Big) \longrightarrow x\int_0^1 (1-y)\,\psi(y)\,dy - \int_0^x (x-y)\,\psi(y)\,dy.$$

The limit does not depend on $\sigma$. For monomials (Corollary 2.1), $\psi(x) = x^k$ gives $\partial_\alpha \mathbf P^\alpha_x(T_1 < T_0)|_{\alpha=0} = \binom{k+2}{2}^{-1} x(1-x^{k+1})$, and $\psi(x) = (1-x)^k$ gives $\binom{k+2}{2}^{-1}(1-x)\big(1-(1-x)^{k+1}\big)$.

**Corollary (generalized one-third rule).** For linear frequency dependence $\psi(y) = \beta - \gamma y$,

$$\mathbf P^\alpha_x(X_T = 1) = x + \alpha\,x(1-x)\Big(\beta - \frac{\gamma}{3}(1+x)\Big) + O(\alpha^2),$$

so for fixed initial frequency $x$ and all sufficiently small $\alpha > 0$, selection **raises** the fixation probability above its neutral value $x$ if $\psi\big(\frac{1+x}{3}\big) > 0$ and **lowers** it if $\psi\big(\frac{1+x}{3}\big) < 0$. If $\psi\big(\frac{1+x}{3}\big) = 0$ the first-order term vanishes and the sign is decided at order $\alpha^2$ or higher. As $x \to 0$ the threshold point tends to $1/3$, giving the [one-third rule](../../../genetic-drift-and-discrete-models/moran-model/one-third-rule-under-weak-selection.md): fixation is favored if $\psi(1/3) > 0$ and disfavored if $\psi(1/3) < 0$.

**Correction to the printed rule.** The source (Section 1, after Eq. (1.3)) prints: the fixation probability "is, for small positive $\alpha$ and fixed initial frequency $x$, larger than $x$ … if and only if $\psi(\frac{1+x}{3}) > 0$" (and the same "if and only if $\psi(\frac13) > 0$" for small $x$ in its opening paragraph). Expansion (1.3) only determines the sign when $\psi(\frac{1+x}{3}) \ne 0$, and the "only if" direction fails at equality. Example: $x = 4/5$, $\psi(y) = \frac95 - 3y$, so $\psi(\frac{1+x}{3}) = \psi(\frac35) = 0$; expanding the exact formula $P^\alpha_x = S(x)/S(1)$ (Expansion) to second order gives $P^\alpha_x(X_T = 1) = x + \frac{108}{15625}\alpha^2 + O(\alpha^3)$, with $\frac{108}{15625} \approx 0.0069$, so the fixation probability is larger than $x$ for all small $\alpha > 0$ although $\psi(\frac{1+x}{3}) > 0$ is false. The page therefore states the two strict one-sided implications.

## Depends on

- [The one-third rule for weak selection in the Moran process](../../../genetic-drift-and-discrete-models/moran-model/one-third-rule-under-weak-selection.md)

## Expansion

The fixation probability is $P_x = S(x)/S(1)$ with scale function $S(x) = \int_0^x \exp\!\big(-2\alpha\int_0^y \psi(z)\,dz\big)\,dy$, because $\mu/\sigma^2 = \psi$; the volatility cancels from the scale density, which is why the first-order term is independent of $\sigma$. Expanding the exponential to first order in $\alpha$ gives $S(x) \approx x - 2\alpha\int_0^x (x-y)\psi(y)\,dy$, and the quotient produces the stated limit. For linear $\psi$, both integrals are polynomials, and the sign of the correction is the sign of $\psi$ at the point $(1+x)/3$.

## Sources

- Peter Pfaffelhuber and Anton Wakolbinger, "Fixation probabilities and hitting times for low levels of frequency-dependent selection", *Theor. Popul. Biol.* 124 (2018), 61-69. <https://doi.org/10.1016/j.tpb.2018.09.003>
- Preprint version (the locators in this item follow its numbering): Peter Pfaffelhuber and Anton Wakolbinger, "Fixation probabilities and hitting times for low levels of frequency-dependent selection", arXiv:1801.01584 (2018), Section 1 (Eqs. (1.1)–(1.3) and the printed "if and only if" statements of the one-third rule and its generalization), Section 2, Theorem 1, Corollary 2.1, <https://doi.org/10.48550/arXiv.1801.01584>.
