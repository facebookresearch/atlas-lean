# Tropicalization approximates permanent networks

This page concerns mass-action systems whose rate constants are powers of a small parameter. It compares the solution of the full system with the solution of its tropicalization, in which each right-hand side is replaced by its dominant monomials, when both start from the same initial data.

**Setting.** Consider mass-action kinetics with reactions $\sum_i \alpha_{ji} A_i \to \sum_k \beta_{jk} A_k$ and rates $R_j(\mathbf{x}) = k_j \mathbf{x}^{\boldsymbol\alpha_j}$, so that $\dot{\mathbf{x}} = F(\mathbf x) = \sum_j k_j (\boldsymbol\beta_j - \boldsymbol\alpha_j)\mathbf{x}^{\boldsymbol\alpha_j}$; this is the *full system*. Its right-hand side for species $i$ is $F_i(\mathbf{x}) = P_i(\mathbf{x}) = P_i^+(\mathbf{x}) - P_i^-(\mathbf{x})$, where $P_i^+$ collects the production terms and $P_i^-$ the degradation terms, both polynomials with positive coefficients. Suppose rate constants are powers of a small parameter, $k_j = \bar k_j \epsilon^{\gamma_j}$ with $\bar k_j$ independent of $\epsilon$, and rescale concentrations $x_i = \epsilon^{a_i}\bar x_i$.

For a polynomial $\sum_{\boldsymbol\alpha} c_{\boldsymbol\alpha} \mathbf x^{\boldsymbol\alpha}$, $\mathrm{Dom}$ returns the monomial of largest absolute value with its sign: $\mathrm{Dom} = \mathrm{sign}(c_{\boldsymbol\alpha_{\max}}) \exp(\max_{\boldsymbol\alpha} (\log|c_{\boldsymbol\alpha}| + \langle \mathbf u, \boldsymbol\alpha \rangle))$ with $\mathbf u = (\log x_1, \dots, \log x_n)$, where $\boldsymbol\alpha_{\max}$ is the exponent at which the maximum is attained. The *complete tropicalization* is the system $\dot x_i = \hat F_i(\mathbf x) = \mathrm{Dom}\, P_i(\mathbf x)$. The *two-term tropicalization* is the system $\dot x_i = \hat F_i(\mathbf x) = \mathrm{Dom}\, P_i^+(\mathbf x) - \mathrm{Dom}\, P_i^-(\mathbf x)$. The difference $F - \hat F$ is the *discarded remainder*. Here $|\cdot|$ is a norm on $\mathbb R^n$.

*Permanence.* The system is *permanent* if there are constants $C_- > 0$ and $C_+ > 0$, renormalization exponents $\mathbf a$ and a time $T_0(\mathbf x(0))$, all independent of $\epsilon$ as $\epsilon \to 0$, such that the renormalized concentrations satisfy $C_- < \bar x_i(t) < C_+$ for all $t > T_0(\mathbf x(0))$ and every $i$.

**Proposition.** If the full system is permanent, the solutions $x$ of the full system and $\hat x$ of its complete or two-term tropicalization (each right-hand side replaced by its dominant monomials) from the same initial data satisfy $|x(t) - \hat x(t)| < C_1 \epsilon^{\gamma} e^{bt}$ for all $t \ge 0$, where $\gamma > 0$ (a number distinct from the rate exponents $\gamma_j$) and the constants $C_1, b > 0$ are independent of $\epsilon$, for all sufficiently small $\epsilon$, provided that there is a region $D$ of the positive orthant that contains both trajectories for all $t \ge 0$ and on which, for all sufficiently small $\epsilon$, the discarded remainder satisfies $|F(\mathbf x) - \hat F(\mathbf x)| \le K \epsilon^{\gamma}$ and the full vector field satisfies $|F(\mathbf x) - F(\mathbf y)| \le L |\mathbf x - \mathbf y|$, with $K, L > 0$ independent of $\epsilon$; one can take $C_1 = K/L$ and $b = L$. For a fixed $\epsilon$ the bound says nothing, its content is the uniformity in $\epsilon$.

Permanence alone does not give the estimate. The system $\dot x = 1 + x - x^2$, with all $\gamma_j = 0$, is permanent. Its two-term tropicalization $\dot{\hat x} = \max(1, \hat x) - \hat x^2$ stays at $1$ from $\hat x(0) = 1$, while $x(t) > 1$ for all $t > 0$, and this gap does not depend on $\epsilon$.

## Proof sketch

When rates and concentrations live on well-separated scales, each species' equation is dominated by its few largest monomials, so the full and the tropicalized right-hand sides differ by terms of higher order in $\epsilon$. The difference $y = x - \hat x$ satisfies $\dot y = (F(x) - F(\hat x)) + (F(\hat x) - \hat F(\hat x))$ and $y(0) = 0$. So $|y|$ grows at most at rate $L|y| + K\epsilon^{\gamma}$, and the Gronwall lemma gives $|y(t)| \le (K/L)\epsilon^{\gamma}(e^{Lt} - 1) < (K/L)\epsilon^{\gamma} e^{Lt}$.

## Related topics

- [Chemical reaction network theory](../../../chemical-reaction-network-theory/README.md)

## Sources

- Vincent Noel, Dima Grigoriev, Sergei Vakulenko and Ovidiu Radulescu, "Tropicalization and tropical equilibration of chemical reactions", in *Contemporary Mathematics*, American Mathematical Society, 2014, 261–275, <https://doi.org/10.1090/conm/616/12316>. Preprint version: arXiv:1303.3963 (2013), Section 3, Proposition 3.2, <https://doi.org/10.48550/arXiv.1303.3963>.
