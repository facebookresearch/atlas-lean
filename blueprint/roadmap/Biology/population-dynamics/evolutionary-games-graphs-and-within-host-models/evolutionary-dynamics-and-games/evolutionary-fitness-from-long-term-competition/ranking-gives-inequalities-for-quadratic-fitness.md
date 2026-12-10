# Ranking gives inequalities for quadratic fitness

This page is about rebuilding an evolutionary fitness function from simulated long-term competition between several inherited strategies. It asks what the ranking of the strategies by long-run growth tells us about the coefficients of a quadratic fitness function of the life-history parameters.

**Setting.** Inherited strategies $v$ range over a compact subset of a metric space $V$ with a Borel measure. The abundance $\rho(v,t) \ge 0$ of strategy $v$ evolves as $\partial_t\rho(v,t) = F_v\big(\rho, t, \vec M(v)\big)$. Here $F_v$ is the function, given by the concrete population model, that sets the rate of change of $\rho(v,t)$. The vector $\vec M(v) = (M_1(v), \dots, M_n(v))$ holds the life-history parameters, which are functions of $v$ for scalar traits or functionals of $v$ for function-valued traits (traits that are themselves functions, such as a daily trajectory). The total population is uniformly bounded, and inheritance is clonal ($\rho(v, t_0) = 0$ implies $\rho(v,t) = 0$ for $t > t_0$).

**Ranking order and rates.** Strategy $v$ is fitter than $w$, written $v \succ w$, if $\rho(w', t)/\rho(v', t) \to 0$ as $t \to \infty$ uniformly for $v'$, $w'$ in neighbourhoods of $v$, $w$. The long-run average per-capita rate of $v$ is $R_v = \lim_{T\to\infty}\frac1T\int_0^T \partial_t\rho(v,t)/\rho(v,t)\,dt$. These rates exist uniformly when this limit exists and the convergence is uniform in $v \in V$.

**Fitness.** The order is represented by a function $Y(v) = J(\vec M(v))$ if $Y(v) > Y(w)$ whenever $v \succ w$. On this page $J$ is the quadratic $J(\vec M) = \sum_i B_i M_i + \sum_{i \le j} C_{ij}M_iM_j$ with real coefficients $B_i$ and $C_{ij}$.

**Notation.** $v_1, \dots, v_N$ are $N$ strategies, $R_k$ is the long-run average per-capita rate of $v_k$, and $\vec M_k = \vec M(v_k)$ is its parameter vector. $\vec B = (B_1, \dots, B_n)$, and $\vec B\,\vec x = \sum_i B_i x_i$. $C$ is the $n \times n$ matrix with entries $C_{ij}$ for $i \le j$ and zeros below the diagonal, so $\vec M C \vec M^{\top} = \sum_{i \le j} C_{ij}M_iM_j$, where $^{\top}$ is transposition.

**Theorem.** Suppose that the long-run average per-capita rates exist uniformly, and that the order does not depend on initial conditions and is represented by $Y(v) = J(\vec M(v))$ with $J$ the quadratic above. Simulating the joint long-term dynamics of $N$ strategies $v_1, \dots, v_N$ and ranking them by $R_1 > R_2 > \dots > R_N$ yields the $N - 1$ linear inequalities

$$\vec B\,(\vec M_{k+1} - \vec M_k) + \vec M_{k+1}C\vec M_{k+1}^{\top} - \vec M_k C \vec M_k^{\top} < 0, \qquad k = 1, \dots, N-1,$$

in the unknown coefficients $B_i$, $C_{ij}$. In particular, the coefficients of $J$ satisfy them, so this system is feasible.

**Proof.** For each $k$, $R_k > R_{k+1}$ gives $v_k \succ v_{k+1}$ by [Larger long-run growth rate implies higher rank](larger-long-run-growth-rate-implies-higher-rank.md). So $Y(v_k) > Y(v_{k+1})$, that is $J(\vec M_{k+1}) - J(\vec M_k) < 0$, and written out this is the $k$-th inequality.

**Remarks.** In practice $J$ is only smooth, and near a reference point it is approximated by $Y \approx \sum_i B_i M_i + \sum_{i \le j} C_{ij}M_iM_j$. Then the inequalities hold only approximately, and the system can be inconsistent. The coefficients are normalized, e.g. $B_1 = 1$ (possible when $B_1 > 0$), and the system is solved by linear programming, for example the Simplex method. The evolutionarily optimal strategy maximizes the fitted $Y$ over the feasible set (the parameter vectors $\vec M(v)$ that strategies can attain), which for function-valued traits is typically attained on the boundary of the attainable parameter region.

## Expansion

Ranking only needs the sign of the long-run growth difference, so the method uses competition outcomes rather than an assumed optimization criterion. A quadratic $Y$ makes the final maximization over function-valued strategies (such as a daily depth trajectory of migrating zooplankton) semi-analytic. If too many strategies are ranked, the inequalities can become infeasible, signalling that the quadratic model of $Y$ is too crude on that region. The approach fails when the ranking depends on initial conditions (frequency-dependent selection), although special cases such as a single predator with competing prey strategies can still be handled.

## Sources

- S. K. Sandhu, A. Morozov, O. Kuzenkov, "Revealing evolutionarily optimal strategies in self-reproducing systems via a new computational approach", Bulletin of Mathematical Biology 81 (2019) 4701–4725, Sect. 2.2: Assumptions 1–3, eqs. (4)–(6), <https://doi.org/10.1007/s11538-019-00663-4>, PMCID: PMC6874526.
