
# Competitive search economy with adverse selection

A unit measure of agents has types $i \in \mathcal I = \{1, \dots, I\}$ with shares $\pi_i > 0$; an agent's type is private. Ex ante identical principals may post a contract at cost $k > 0$. Matched pairs take an action $y$ in a nonempty compact metric space $\mathcal Y$. A principal matched with a type-$i$ agent gets $v_i(y) - k$, a principal who posts but does not match gets $-k$, a type-$i$ agent matched gets $u_i(y)$, and the unmatched get $0$; each $u_i$ and $v_i$ is continuous.

A *contract* is a revelation mechanism $C = (y_1, \dots, y_I) \in \mathcal Y^I$; it is *incentive compatible* if $u_i(y_i) \ge u_i(y_j)$ for all $i, j$, and $\mathcal C$ is the set of incentive compatible contracts. Agents direct their search. $\Theta(C) \in [0, \infty]$ is the ratio of principals to applicants at $C$, and $\Gamma(C) = (\gamma_1(C), \dots, \gamma_I(C))$ is the type composition of its applicants, a point of the unit simplex. An applicant matches with probability $\mu(\Theta(C))$, and a principal meets a type-$i$ agent with probability $\eta(\Theta(C))\, \gamma_i(C)$. Here $\mu \colon [0, \infty] \to [0, 1]$ is nondecreasing, $\eta$ is nonincreasing, $\mu(\theta) = \theta \eta(\theta)$ for finite $\theta$, both functions are continuous on $[0,\infty]$, $\eta(\infty)=0$, $\bar\eta = \eta(0) > 0$ and $\mu(\infty) > 0$.

A *competitive search equilibrium* is $\bar U \in [0, \infty)^I$, a measure $\lambda$ on $\mathcal C$ with support $\bar{\mathcal C}$, and functions $\Theta$ and $\Gamma$ on $\mathcal C$ such that:

1. (profit maximization and free entry) $\eta(\Theta(C)) \sum_i \gamma_i(C)\, v_i(y_i) \le k$ for all $C \in \mathcal C$, with equality on $\bar{\mathcal C}$;
2. (optimal search) $\bar U_i$ is the supremum of $\{0\}\cup\{\mu(\Theta(C'))u_i(y'_i) : C'\in\bar{\mathcal C}\}$; $\bar U_i \ge \mu(\Theta(C))\, u_i(y_i)$ for all $C \in \mathcal C$, with equality if $\Theta(C) < \infty$ and $\gamma_i(C) > 0$; and if $u_i(y_i) < 0$, then $\Theta(C) = \infty$ or $\gamma_i(C) = 0$;
3. (market clearing) $\int_{\bar{\mathcal C}} \gamma_i(C)/\Theta(C)\, d\lambda(C) \le \pi_i$ for every $i$, with equality if $\bar U_i > 0$.

Let

$$\bar{\mathcal Y}_i = \{y \in \mathcal Y : \bar\eta\, v_i(y) \ge k,\ u_i(y) \ge 0\}, \qquad \bar{\mathcal Y} = \bigcup_i \bar{\mathcal Y}_i.$$

The standing assumptions are:

- (A1, monotonicity) $v_1(y) \le \dots \le v_I(y)$ for $y \in \bar{\mathcal Y}$;
- (A2, local non-satiation) for every $i$, every $y \in \bar{\mathcal Y}_i$ and every $\varepsilon > 0$, some $y'$ within $\varepsilon$ of $y$ has $v_i(y') > v_i(y)$ and $u_j(y') \le u_j(y)$ for all $j < i$;
- (A3, sorting) for $y \in \bar{\mathcal Y}_i$ and $\varepsilon > 0$, some $y'$ within $\varepsilon$ of $y$ has $u_j(y') > u_j(y)$ for all $j \ge i$ and $u_j(y') < u_j(y)$ for all $j < i$.

The *recursive problem* (P): given $\bar U_1, \dots, \bar U_{i-1}$, problem (P-$i$) is

$$\max_{\theta \in [0, \infty],\ y \in \mathcal Y}\ \mu(\theta)\, u_i(y) \quad \text{s.t.} \quad \eta(\theta)\, v_i(y) \ge k, \qquad \mu(\theta)\, u_j(y) \le \bar U_j \ (j < i).$$

A set $\mathcal I^* \subset \mathcal I$ and vectors $\bar U$, $(\theta_i)_{i \in \mathcal I^*}$, $(y_i)_{i \in \mathcal I^*}$ *solve* (P) if: $\mathcal I^*$ is the set of $i$ for which the constraint set of (P-$i$) is nonempty and its maximum is positive; for $i \in \mathcal I^*$, $(\theta_i, y_i)$ solves (P-$i$) and $\bar U_i = \mu(\theta_i) u_i(y_i)$; and $\bar U_i = 0$ for $i \notin \mathcal I^*$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of functions, measures and optimization problems; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- V. Guerrieri, R. Shimer and R. Wright, "Adverse selection in competitive search equilibrium", *Econometrica* 78(6):1823–1862, 2010, <https://doi.org/10.3982/ECTA8535> (version read: the authors' final revision, May 18, 2010, on the first author's site, <https://cpb-us-w2.wpmucdn.com/voices.uchicago.edu/dist/6/2265/files/2020/09/screening_2010_05_18.pdf>; its numbering may differ from the journal article): Section 2.1 (pp. 6–7), Assumptions A1–A3 in Section 2.2 (pp. 7–8), Definition 4 in the Appendix (the proof of Proposition 5, p. 33) for equilibrium with posted mechanisms, the main-text Definition 1 (p. 10) for its contract-posting version, and Section 3, problems (P-$i$) and (P) (p. 12).
