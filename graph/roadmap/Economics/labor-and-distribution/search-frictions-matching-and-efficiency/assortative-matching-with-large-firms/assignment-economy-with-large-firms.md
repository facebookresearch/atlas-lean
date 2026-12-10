
# Assignment economy with large firms

Worker types $x \in [0, \infty)$ and firm types $y \in [0, \infty)$ are distributed according to finite Borel measures $H_w$ and $H_f$. Each firm owns one unit of a resource, such as a manager's time, and can spread it over worker types. Output is given by a function $F \colon [0, \infty)^4 \to \mathbb R$, written $F(x, y, l, r)$: a firm of type $y$ that puts resources $r$ on $l$ workers of type $x$ produces $F(x, y, l, r)$. Total output is the sum over worker types. $F$ is twice continuously differentiable, has constant returns in the quantities, $F(x, y, \lambda l, \lambda r) = \lambda F(x, y, l, r)$ for $\lambda > 0$, and satisfies $F_{33} < 0$ on $(0, \infty)^4$. It is positive, strictly increasing and strictly concave in each quantity in the interior, $F(x, y, l, 0) = 0$, and $\lim_{l \to 0} F_3 = \infty$, $\lim_{l \to \infty} F_3 = 0$. Subscripts denote partial derivatives in the order $(x, y, l, r)$. The *output per unit of resource* at *factor intensity* $\theta = l/r$ is

$$f(x, y, \theta) = F(x, y, \theta, 1), \qquad \text{so that} \qquad F(x, y, l, r) = r\, f(x, y, l/r) \quad (r > 0).$$

Given a wage schedule $w \colon [0, \infty) \to [0, \infty)$, a firm of type $y$ puts its resources only on pairs $(x, \theta)$ that solve

$$\max_{x \ge 0,\ \theta \ge 0}\ f(x, y, \theta) - \theta\, w(x).$$

A *resource allocation* is a Borel measure $\mathcal R$ on $[0, \infty)^3$, where $\mathcal R(A \times B \times \Theta)$ is the amount of resources that firms with types in $B$ put on workers with types in $A$ at intensities in $\Theta$. It is *feasible* if:

- its marginal on firm types is at most $H_f$;
- the workers hired are at most $H_w$: for every Borel set $A$ of worker types,

    $$\int_{A \times [0, \infty) \times [0, \infty)} \theta\, d\mathcal R \le H_w(A).$$

An *equilibrium* is a pair $(w, \mathcal R)$ of a nonnegative wage schedule and a feasible allocation such that:

1. (optimality) every $(x, y, \theta)$ in the support of $\mathcal R$ solves the firm's problem of type $y$;
2. (market clearing) on every interval of worker types where $w > 0$, the workers hired equal $H_w$.

The *type allocation* is the projection of $\mathcal R$ on $(x, y)$. Matching is:

- *positive assortative* if for almost all firm types $y, y'$ any two points $(x, y), (x', y')$ of its support satisfy $(x' - x)(y' - y) \ge 0$;
- *negative assortative* if they satisfy $(x' - x)(y' - y) \le 0$;
- *differentially assortative* if the support of $\mathcal R$ lies on the curve $\{(x, \mu(x), \theta(x))\}$ for differentiable functions $\mu$ and $\theta$, with $\theta > 0$ and $\mu$ strictly monotone.

## Depends on

None: the definition is stated directly in terms of measures and real functions; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 2, the agents, the output function with constant returns, the firm's problems (1) and (2), feasibility (3) and (4), Definition 1, and the definitions of assortative matching. The source assumes $F$ strictly concave in each quantity; this page assumes the strict sign $F_{33} < 0$, which the source uses through $F_{34} > 0$. The source writes feasibility with distribution functions; this page writes it with measures.
