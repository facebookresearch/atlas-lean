# Non-equilibrium potential of one-species birth–death reaction networks

**Setting.** Let a reaction network have a single species $S$ and finitely many reactions $r$, each a birth $y_r S \to (y_r + 1) S$ or a death $y_r S \to (y_r - 1) S$, with rate constants $\kappa_r \ge 0$, at least one birth and at least one death having a positive rate constant. Let $b(u) = \sum_{\text{births } r} \kappa_r u^{y_r}$ and $d(u) = \sum_{\text{deaths } r} \kappa_r u^{y_r}$ (reactions with the same source add their rate constants). For a volume $V > 0$, the birth and death rates at count $i$ are $p^V_i = \sum_{\text{births } r} \kappa_r V^{1 - y_r}\, i(i-1)\cdots(i - y_r + 1)$ and $q^V_i = \sum_{\text{deaths } r} \kappa_r V^{1 - y_r}\, i(i-1)\cdots(i - y_r + 1)$, a falling factorial being $0$ when $i < y_r$. Fix a lowest state $i_0$, independent of $V$, such that $p^1_i > 0$ and $q^1_i > 0$ for every $i > i_0$. The modified chain on $\{i \ge i_0\}$ has no deaths at $i_0$, birth rate $1$ at $i_0$ when $p^V_{i_0} = 0$, and all other rates unchanged; write $\tilde p^V_i$ for its birth rates. A stationary law at volume $V$ is a probability law $\pi$ on $\mathbb Z_{\ge 0}$ with $\pi(i) = 0$ for $i < i_0$, $\pi(i) > 0$ for $i \ge i_0$, and $\pi(i)\, \tilde p^V_i = \pi(i+1)\, q^V_{i+1}$ for every $i \ge i_0$; its non-equilibrium potential is $-\ln \pi$. Let $\ell(u) = \ln\big(b(u)/d(u)\big)$; its value at $u = 0$, where $d$ vanishes, does not affect the integrals below.

**Theorem.** Suppose $\deg d > \deg b$, or $\deg d = \deg b$ and the leading coefficient of $d$ is larger than that of $b$. Then:

1. for every $V > 0$ a stationary law $\pi^V$ exists;
2. $\ell$ is integrable on $[0, y]$ for every $y \ge 0$, and some $x_{\max} \ge 0$ maximises $y \mapsto \int_0^{y} \ell(u)\, du$ on $[0, \infty)$;
3. with $g(x) = -\int_{x_{\max}}^{x} \ell(u)\, du$: for every choice of stationary laws $\pi^V$ ($V > 0$), every sequence of volumes $V_n > 0$ with $V_n \to \infty$, every sequence of counts $i_n \ge i_0$ and every $x > 0$ with $i_n / V_n \to x$,

    $$-\frac{1}{V_n} \ln \pi^{V_n}(i_n) \to g(x);$$

4. for every $x > 0$, $g$ is differentiable at $x$ with $g'(x) = -\ell(x)$, and $-\ell(x)\,\big(b(x) - d(x)\big) \le 0$;
5. if $x(t)$ is positive on an interval $[t_1, t_2]$ and $\dot x(t) = b(x(t)) - d(x(t))$ at every $t \in [t_1, t_2]$, then $t \mapsto g(x(t))$ is nonincreasing on $[t_1, t_2]$.

## Remarks

The source's claims beyond the statement above. Anderson, Craciun, Gopalkrishnan and Wiuf, arXiv:1410.4820v2, Section 4.1: "Let $i_0 \in \mathbb{Z}_{\ge 0}$ be the smallest value such that (i) all birth rates of $i_0$ are non-zero, that is, $\lambda_n(i_0) > 0$ for $n \ge 0$, and (ii) all death rates of $i_0 + 1$ are non-zero, that is, $\lambda_n(i_0 + 1) > 0$ for $n < 0$. We modify the system by letting $\lambda_n(i_0) = 0$ for $n < 0$." Theorem 9: "a stationary distribution, $\pi^V$, for the modified birth-death process with rates (25) and rate constants $\kappa_n^V$ exists on the irreducible component $\Gamma = \{i| i \ge i_0\}$ if and only if either of the following holds, (1) $n_d > n_u$, or (2) $n_d = n_u$ and $\kappa_{-n_d} > \kappa_{n_u}$, in which case such a $\pi^V$ exists for each choice of $V > 0$" (its displayed conditions (1) and (2) set inline, with the display's alignment spacing removed), and "the function $g(\tilde{x})$ of (27) fulfills condition (2) in Definition 5; that is, $g(\tilde{x})$ decreases along paths of the deterministically modeled system with rate constants $\{\kappa_n\}$." The statement above gives the "if" direction of the existence claim only.

## Proof sketch

An irreducible birth–death chain has the explicit stationary law $\pi^V(x) \propto \prod_{i=i_0+1}^{x} p_{i-1}/q_i$. It is normalisable exactly when the products are summable. For large $i$ the ratio $p_{i-1}/q_i$ behaves like $(\kappa_{n_u}/\kappa_{-n_d})\, V^{n_d-n_u}\, i^{n_u - n_d}$, so under (1) or (2) the products decay faster than geometrically or geometrically, and are summable. With $x = V\tilde x$, the scaled ratio $p_{i-1}/q_i$ at $i = Vu$ tends to $\sum_{n\ge0}\kappa_n u^n / \sum_{n<0}\kappa_n u^{|n|}$. So $\frac1V\ln$ of the product is a Riemann sum converging to $\int_0^{\tilde x}\ln(\cdot)\,du$. The normalising constant contributes the maximum of this integral, by a Laplace argument. The Lyapunov property holds because $g'(x)$ and $\dot x$ have opposite signs: $g' = -\ln(\text{birth}/\text{death})$, while $\dot x = \text{birth} - \text{death}$.

## Sources

- David F. Anderson, Gheorghe Craciun, Manoj Gopalkrishnan and Carsten Wiuf, "Lyapunov Functions, Stationary Distributions, and Non-equilibrium Potential for Reaction Networks", *Bulletin of Mathematical Biology* 77 (2015), 1744–1767, <https://doi.org/10.1007/s11538-015-0102-8>. Preprint version: arXiv:1410.4820 (2014), Definitions 1 and 5, Section 4.1, Theorem 9 and Example 10, <https://doi.org/10.48550/arXiv.1410.4820>.
