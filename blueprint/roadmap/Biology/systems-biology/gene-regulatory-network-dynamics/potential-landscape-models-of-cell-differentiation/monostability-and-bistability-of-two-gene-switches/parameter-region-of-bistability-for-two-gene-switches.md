# Parameter region of bistability for two-gene switches

**Setting.** The system $\dot x = \alpha f(y) - x$, $\dot y = \beta g(x) - y$ on $\mathbb{R}_+^2$ with $f, g$ both increasing or both decreasing and $\gamma^{1/2}$-convex, at least one strictly (see [$\gamma^{1/2}$-convexity criterion for at most bistability of two-gene switches](gamma-half-convexity-criterion-for-two-gene-odes.md)).

**Theorem (mono/bistability alternative).** Let

$$
E_1^> = \Big\{ (x, y) \in \mathbb{R}_+^2 : \frac{x g'(x)}{g(x)} \cdot \frac{y f'(y)}{f(y)} > 1 \Big\}, \qquad G_1(x, y) = \Big( \frac{x}{f(y)}, \frac{y}{g(x)} \Big).
$$

1. If $(\alpha, \beta) \in G_1(E_1^>)$, the system has exactly three equilibria, of which exactly two are stable (bistable).
2. If $(\alpha, \beta)$ lies outside the closure $\overline{G_1(E_1^>)}$, the system has a unique equilibrium, which is stable (monostable).

More generally, for $n\ge1$ let

$$E_n=\Big\{(x,y)\in(\mathbb{R}_+^n)^2:\ \frac{x_i}{f(y_i)}=\frac{x_j}{f(y_j)},\ \frac{y_i}{g(x_i)}=\frac{y_j}{g(x_j)}\ \text{and}\ x_i\ne x_j\ \text{for all } i\ne j\Big\}$$

(so the $n$ points $(x_i,y_i)$ have pairwise distinct $x_i$ and one common $G_1$-image; $E_1=\mathbb{R}_+^2$), let $G_n:E_n\to\mathbb{R}_+^2$, $G_n(x,y)=G_1(x_i,y_i)$ (independent of $i$), and let $E_n^>$ and $E_n^{\ge}$ be the subsets of $E_n$ where $\min_i\frac{x_ig'(x_i)}{g(x_i)}\frac{y_if'(y_i)}{f(y_i)}$ is $>1$, respectively $\ge1$. Then: if $(\alpha, \beta) \in G_n(E_n^>)$ there are at least $2n + 1$ equilibria; if there are $2n$ or more equilibria then $(\alpha, \beta) \in G_n(E_n^{\ge})$; and $E_n^> = \emptyset$ forces at most $2n - 1$ equilibria for all $(\alpha, \beta)$.

**Corollary (Hill repressors).** For $f(z) = 1/(1 + z^a)$ and $g(z) = 1/(1 + z^b)$ with $a, b \ge 1$, put $\rho = ab$. If $\rho = 1$, i.e. $a = b = 1$, then $E_1^> = \emptyset$ and the switch is monostable for all $\alpha, \beta$. If $\rho > 1$, with $x^- = (\rho - 1)^{-1/b}$, $y^- = (\rho - 1)^{-1/a}$ and $r^-(x) = \big( (1 + x^b)/((\rho - 1) x^b - 1) \big)^{1/a}$,

$$
E_1^> = \{ (x, y) \in (x^-, \infty) \times (y^-, \infty) : y > r^-(x) \},
$$

and, by the alternative above, $G_1(E_1^>)$ lies in the bistable region and the complement of its closure in the monostable region; the source leaves the number of equilibria on the boundary of $G_1(E_1^>)$ open (captions of its parameter-space figures). Explicit formulas are also given for shifted Hill functions $(1 + \lambda z^a)/(1 + z^a)$, $\lambda \in [0, 1)$, where the threshold becomes $\rho = ab\,\phi(\lambda_1)\phi(\lambda_2) \ge 1$ with $\phi(\lambda) = (1 - \sqrt{\lambda})/(1 + \sqrt{\lambda})$.

## Depends on

- [Gamma-half-convexity criterion for two-gene ODEs](gamma-half-convexity-criterion-for-two-gene-odes.md)
- [Gamma-half-convexity criterion for cyclic ODEs](gamma-half-convexity-criterion-for-cyclic-odes.md)
- [Hill repression function](../../../regulatory-and-signalling-circuits/genetic-toggle-switch/hill.md)

## Expansion

A point $(x, y)$ is an equilibrium for the parameters $G_1(x, y)$, and the map $F = \alpha f \circ \beta g$ satisfies $F'(x) = \frac{x g'(x)}{g(x)} \frac{y f'(y)}{f(y)}$ there. So $(x, y) \in E_1^>$ means that $(x,y)$ is an unstable fixed point with $F' > 1$, which, $F$ being bounded and continuous, forces two further fixed points; the three-equilibria bound then gives exactly three. Outside $\overline{G_1(E_1^>)}$ every equilibrium has $F' < 1$, and a counting argument leaves only one. For Hill functions the elasticity product is $\frac{a y^a}{1 + y^a} \frac{b x^b}{1 + x^b}$, which can exceed $1$ only when $ab > 1$.

## Sources

- J. Guilberteau, C. Pouchol, N. Pouradier Duteil, "Monostability and bistability of biological switches", arXiv:2104.04227 (2021): Section 4 (general framework: sets $E_n$, $E_n^>$, $E_n^{\ge}$, maps $G_n$, the $2n+1$ equilibria proposition and its corollary, the mono/bistability alternative theorem, examples with Hill and shifted Hill functions). <https://doi.org/10.48550/arXiv.2104.04227> Published version: Journal of Mathematical Biology 83 (2021) 65, <https://doi.org/10.1007/s00285-021-01687-y>.
