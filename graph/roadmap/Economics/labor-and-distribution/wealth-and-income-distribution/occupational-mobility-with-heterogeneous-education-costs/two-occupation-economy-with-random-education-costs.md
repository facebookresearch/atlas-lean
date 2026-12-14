
# Two-occupation economy with random education costs

A continuum of families $j \in [0, 1]$ has one adult in each generation $t = 0, 1, 2, \dots$, who is either unskilled ($n$) or skilled ($s$); $\lambda_t$ is the fraction of skilled adults, the *skill ratio*.

- **Production and wages.** A constant-returns, twice continuously differentiable, strictly concave production function with Inada conditions has marginal products $h^n(\lambda)$ of unskilled and $h^s(\lambda)$ of skilled labor, with $h^n$ strictly increasing, $h^s$ strictly decreasing, $h^n(0) = 0 = h^s(1)$ and $h^n(1) = h^s(0) = \infty$. Let $\bar\lambda \in (0, 1)$ solve $h^n(\bar\lambda) = h^s(\bar\lambda)$, and let $\underline\lambda$ solve $h^n(\underline\lambda) = \underline w$, where $\underline w > 0$ is a reservation wage. Wages are $w^n(\lambda) = \underline w$, $h^n(\lambda)$, $h^n(\bar\lambda)$ and $w^s(\lambda) = h^s(\underline\lambda)$, $h^s(\lambda)$, $h^s(\bar\lambda)$ according as $\lambda \le \underline\lambda$, $\lambda \in (\underline\lambda, \bar\lambda)$ or $\lambda \ge \bar\lambda$.
- **Education.** A child becomes skilled only if its parent pays the child's education cost $x \ge 0$; costs are i.i.d. across children with distribution function $F$ on $[\underline x, \bar x]$, a mixture of a continuous density and finitely many mass points. Let $F^0(x)$ be the fraction of children with cost strictly below $x$. Parents cannot borrow, and there are no other transfers between generations.
- **Preferences.** A parent with income $w$ chooses $I \in \{0, 1\}$ (educate or not) to maximize $U(w - x I) + V(w')$, where $w'$ is the child's income, $U$ and $V$ are strictly increasing and continuously differentiable, and $U$ is strictly concave.
- **Incentives.** Given the skill ratios $\lambda_t$ now and $\lambda_{t+1}$ next generation, the benefit of education is $B(\lambda_{t+1}) = V(w^s(\lambda_{t+1})) - V(w^n(\lambda_{t+1}))$, and the sacrifice of a parent in occupation $o$ is $C^o(\lambda_t, x) = U(w^o(\lambda_t)) - U(w^o(\lambda_t) - x)$. The threshold $x^o(\lambda_t, \lambda_{t+1})$ solves $B(\lambda_{t+1}) = C^o(\lambda_t, x)$. The fraction of households that strictly prefer to educate, and the measures of indifferent unskilled and skilled households, are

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
