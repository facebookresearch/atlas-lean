
# Two-occupation economy with random education costs

A continuum of families $j \in [0, 1]$ has one adult in each generation $t = 0, 1, 2, \dots$, who is either unskilled ($n$) or skilled ($s$); $\lambda_t$ is the fraction of skilled adults, the *skill ratio*.

- **Production and wages.** A constant-returns production function $H$ has intensive form $g(\lambda) = H(1 - \lambda, \lambda)$, twice continuously differentiable and strictly concave on $(0, 1)$. Its marginal products are $h^n(\lambda) = g(\lambda) - \lambda g'(\lambda)$ of unskilled and $h^s(\lambda) = g(\lambda) + (1 - \lambda) g'(\lambda)$ of skilled labor, with $h^n(\lambda) \to 0$ and $h^s(\lambda) \to \infty$ as $\lambda \to 0^+$, and $h^s(\lambda) \to 0$ and $h^n(\lambda) \to \infty$ as $\lambda \to 1^-$. Let $\bar\lambda \in (0, 1)$ satisfy $h^n(\bar\lambda) = h^s(\bar\lambda)$, let $\underline w > 0$ be a reservation wage, and let $\underline\lambda \in (0, \bar\lambda)$ satisfy $h^n(\underline\lambda) = \underline w$. Wages are $w^n(\lambda) = \underline w$, $h^n(\lambda)$, $h^n(\bar\lambda)$ and $w^s(\lambda) = h^s(\underline\lambda)$, $h^s(\lambda)$, $h^s(\bar\lambda)$ according as $\lambda \le \underline\lambda$, $\underline\lambda < \lambda < \bar\lambda$ or $\lambda \ge \bar\lambda$.
- **Education.** A child becomes skilled only if its parent pays the child's education cost $x$. Costs are independent across children, with one common law $F$ in both parental occupations given by a probability measure on $\mathbb{R}$ that is the sum of a continuous density on $[\underline x, \bar x]$, where $0 \le \underline x \le \bar x$, and finitely many mass points of positive mass in $[\underline x, \bar x]$. Within each group let $F(x)$ and $F^0(x)$ be the fractions of children with cost at most $x$ and strictly below $x$. The formulas do not impose $x \le w$. For a no-borrowing interpretation assume `costHigh ≤ reservationWage`. There are no other transfers between generations.
- **Preferences.** A parent with income $w$ chooses $I \in \{0, 1\}$ (educate or not) to maximize $U(w - x I) + V(w')$, where $w'$ is the child's income, $U$ and $V$ are strictly increasing and continuously differentiable on $\mathbb{R}$, and $U$ is strictly concave.
- **Incentives.** Given the skill ratios $\lambda_t$ now and $\lambda_{t+1}$ next generation, the benefit of education is $B(\lambda_{t+1}) = V(w^s(\lambda_{t+1})) - V(w^n(\lambda_{t+1}))$, and the sacrifice of a parent in occupation $o$ is $C^o(\lambda_t, x) = U(w^o(\lambda_t)) - U(w^o(\lambda_t) - x)$. The threshold $x^o(\lambda_t, \lambda_{t+1})$ is the $x \ge 0$ with $C^o(\lambda_t, x) = B(\lambda_{t+1})$. The fraction of households that strictly prefer to educate, and the measures of indifferent unskilled and skilled households, are

    $$\sigma(\lambda_t, \lambda_{t+1}) = (1 - \lambda_t) F^0(x^n) + \lambda_t F^0(x^s), \qquad i^n = (1 - \lambda_t)\bigl[F(x^n) - F^0(x^n)\bigr], \qquad i^s = \lambda_t \bigl[F(x^s) - F^0(x^s)\bigr],$$

    with the thresholds evaluated at $(\lambda_t, \lambda_{t+1})$.

- **Equilibrium.** $\lambda_{t+1}$ is a *competitive equilibrium skill ratio* given $\lambda_t$ if $\lambda_{t+1} = \sigma + \alpha\, i^n + \beta\, i^s$ for some $\alpha, \beta \in [0, 1]$, all evaluated at $(\lambda_t, \lambda_{t+1})$. Condition (A1) is $F(0) < \bar\lambda$. A *steady state* is a skill ratio $\lambda^*$ that is a competitive equilibrium skill ratio given itself; it has *positive mobility* if in it a positive measure of households have children whose occupation differs from their own.
- **Mobility flows.** For $\lambda \in [0, 1]$, let $u(\lambda)$ be the set of numbers

    $$(1 - \lambda) F^0(x^n(\lambda, \lambda)) + \alpha\, i^n(\lambda, \lambda)$$

    and $d(\lambda)$ the set of numbers

    $$\lambda\,[1 - F(x^s(\lambda, \lambda))] + \beta\, i^s(\lambda, \lambda),$$

    for $\alpha, \beta \in [0, 1]$: the upward and downward flows.

## Depends on

None: the model is stated directly; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history dependence", *Journal of Economic Theory* 137(1):49–78, 2007, <https://doi.org/10.1016/j.jet.2006.03.015> (version read: the publisher's typeset accepted article, marked "article in press"): Section 2, wages (1) and (2), preferences (3), the net benefit and thresholds, (4), Definition 1, (A1), Definition 2 and the flows $u$ and $d$.
