# Generic optimal disclosure solves a concave program over pooling weights

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), suppose the problem is generic in the sense of [generic optimal disclosure](generic-optimal-disclosure-pools-baits-with-switches.md). Write $Z_{ij} = (\pi_i - \pi_j)(v_i - v_j)$, let $U = \{\{i, j\} \subseteq P : i \ne j,\ Z_{ij} \le 0\}$, let $g(a, b) = ab/(a + b)$ for $a + b > 0$ and $g(0, 0) = 0$, and for weights $\beta = (\beta_{ij}, \beta_{ji})_{\{i, j\} \in U} \ge 0$ let

$$
F(\beta) = \sum_{i \in P} p_i \pi_i v_i - \sum_{\{i, j\} \in U} g(\beta_{ij}, \beta_{ji})\, Z_{ij} .
$$

Let $B$ be the set of $\beta \ge 0$ with $\sum_{j : \{i, j\} \in U} \beta_{ij} \le p_i$ for every $i \in P$. Then

1. $F$ is continuous and concave on the nonnegative orthant;
2. for $\beta \in B$, the disclosure rule that, for each $\{i, j\} \in U$ with $\beta_{ij} + \beta_{ji} > 0$, sends one signal for mass $\beta_{ij}$ of prospect $i$ and mass $\beta_{ji}$ of prospect $j$, and reveals each prospect $i$ alone with its remaining mass $p_i - \sum_j \beta_{ij}$, gives the Sender the payoff $F(\beta)$;
3. $F$ attains its maximum on $B$, a profit-maximizing disclosure rule exists, and the Sender's maximal payoff equals $\max_B F$.

## Proof sketch

The partial derivatives of $g$ give, at $(a, b) \ne (0, 0)$, the Hessian

$$
\frac{2}{(a + b)^3} \begin{pmatrix} -b^2 & ab \\ ab & -a^2 \end{pmatrix},
$$

which has determinant $0$ and nonpositive trace, so it is negative semidefinite and $g$ is concave on the open orthant; $g$ is continuous on the closed orthant, since $0 \le g(a, b) \le \min(a, b)$ near the origin, so $g$ is concave on the closed orthant. Since $Z_{ij} \le 0$ on $U$, each term $-g\, Z_{ij}$ is concave, which gives part 1. For part 2, start from full separation, whose payoff is $\sum_i p_i \pi_i v_i$, and merge, for each pair, the parts of $i$ and $j$ to be pooled; by [the merging identity](merging-two-signals-changes-the-senders-payoff.md) this changes the payoff by $-g(\beta_{ij}, \beta_{ji}) Z_{ij}$. For part 3, $B$ is compact, so $F$ attains its maximum there. A profit-maximizing rule exists: a rule is determined, up to relabeling, by the probabilities $q_s$ and the posterior beliefs $\mu_s \in \Delta(P)$ of its signals, which satisfy $\sum_s q_s \mu_s = p$, and its payoff is $\sum_s q_s \varphi(\mu_s)$ with $\varphi(\mu) = (\sum_i \mu_i \pi_i)(\sum_i \mu_i v_i)$. By Carathéodory's theorem in $\mathbb{R}^{N+1}$ (Mathlib's `eq_pos_convex_span_of_mem_convexHull`), the point $(p, \sum_s q_s \varphi(\mu_s))$ is a convex combination of at most $N + 2$ of the points $(\mu_s, \varphi(\mu_s))$, which defines a rule with at most $N + 2$ signals and the same payoff. Over rules with a fixed set of $N + 2$ signals, a compact set of maps $\sigma$, the payoff is continuous, each term $q_s \mathbb{E}[\pi \mid s]\mathbb{E}[v \mid s]$ tending to $0$ with $q_s$, so it attains its maximum, which is then the maximum over all rules. By [generic optimal disclosure](generic-optimal-disclosure-pools-baits-with-switches.md), a profit-maximizing rule has pools of one prospect or of a pair in $U$, and after merging signals with the same pool, which changes nothing by the merging identity and [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md), it is of the form in part 2 for some $\beta \in B$, so its payoff is at most $\max_B F$; part 2 gives the reverse inequality.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)
- [Generic optimal disclosure pools baits with switches](generic-optimal-disclosure-pools-baits-with-switches.md)

## Proof depends on

- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)
- [Generic optimal disclosure pools baits with switches](generic-optimal-disclosure-pools-baits-with-switches.md)
- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section V, the payoff (5), the program (6)–(8) and Lemma 6 with its proof. Item 3 combines the source's statement that the Sender's program can be written as (6)–(8) with the existence of an optimum in Proposition 2. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
