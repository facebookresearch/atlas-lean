# Two-sided Hotelling duopoly

Two platforms, $A$ and $B$, serve two groups of agents, $1$ and $2$, each of total mass $1$, and every agent joins
exactly one platform. Fix real parameters $\alpha_1, \alpha_2$ (cross-group benefits), $t_1, t_2 > 0$ (transport-cost
parameters) and $f_1, f_2$ (per-agent costs), with $t_1 t_2 \neq \alpha_1 \alpha_2$. Platform $i \in \{A, B\}$ charges
the prices $p_1^i, p_2^i \in \mathbb{R}$ to the two groups; write $j$ for the other platform. If platform $i$ has
$n_1^i$ agents of group $1$ and $n_2^i$ of group $2$, an agent of group $1$ obtains $u_1^i = \alpha_1 n_2^i - p_1^i$
there and an agent of group $2$ obtains $u_2^i = \alpha_2 n_1^i - p_2^i$, and the groups divide between the platforms
by the Hotelling rule

$$n_1^i = \tfrac12 + \frac{u_1^i - u_1^j}{2 t_1}, \qquad n_2^i = \tfrac12 + \frac{u_2^i - u_2^j}{2 t_2}, \qquad n_k^j = 1 - n_k^i.$$

Given the four prices, these equations have exactly one solution. The equations for platform $j$ are those for
platform $i$ rewritten with $n_k^j = 1 - n_k^i$, so it suffices to solve those for $i$. Write $a = n_1^i - \tfrac12$,
$b = n_2^i - \tfrac12$ and $\Delta_k = p_k^i - p_k^j$. Then $n_2^i - n_2^j = 2b$, so $u_1^i - u_1^j = 2\alpha_1 b - \Delta_1$, and
likewise $u_2^i - u_2^j = 2\alpha_2 a - \Delta_2$; the share equations become
$2t_1 a - 2\alpha_1 b = -\Delta_1$ and $-2\alpha_2 a + 2t_2 b = -\Delta_2$. As $t_2 > 0$, the second gives
$b = (2\alpha_2 a - \Delta_2)/(2t_2)$; substituting into the first and multiplying by $t_2$ gives
$2(t_1 t_2 - \alpha_1\alpha_2)\,a = -(t_2\Delta_1 + \alpha_1\Delta_2)$, and since $t_1 t_2 \neq \alpha_1\alpha_2$,

$$a = -(t_2\Delta_1 + \alpha_1\Delta_2)/\bigl(2(t_1 t_2 - \alpha_1\alpha_2)\bigr).$$

Then

$$b = \bigl(-\alpha_2(t_2\Delta_1 + \alpha_1\Delta_2) - (t_1 t_2 - \alpha_1\alpha_2)\Delta_2\bigr)/\bigl(2t_2(t_1 t_2 - \alpha_1\alpha_2)\bigr)
= -(\alpha_2\Delta_1 + t_1\Delta_2)/\bigl(2(t_1 t_2 - \alpha_1\alpha_2)\bigr).$$

Every solution therefore equals this pair, and
substituting it back satisfies both equations; that is,

$$n_1^i = \tfrac12 + \frac{\alpha_1 (p_2^j - p_2^i) + t_2 (p_1^j - p_1^i)}{2 (t_1 t_2 - \alpha_1 \alpha_2)}, \qquad
n_2^i = \tfrac12 + \frac{\alpha_2 (p_1^j - p_1^i) + t_1 (p_2^j - p_2^i)}{2 (t_1 t_2 - \alpha_1 \alpha_2)}.$$

These linear expressions are the platforms' market shares at all prices, not truncated to $[0, 1]$. Platform $i$'s
profit is

$$\Pi^i = (p_1^i - f_1)\, n_1^i + (p_2^i - f_2)\, n_2^i .$$

An *equilibrium* is a pair of price pairs $\bigl((p_1^A, p_2^A), (p_1^B, p_2^B)\bigr)$ such that each platform's price
pair maximizes its profit over $\mathbb{R}^2$ given the other platform's price pair, that is, a pure-strategy Nash
equilibrium of the game in which the two platforms choose price pairs in $\mathbb{R}^2$ with payoffs $\Pi^A, \Pi^B$.

## Depends on

- [Pure-strategy Nash equilibrium](../../../../GameTheory/not-yet-classified/part-02/strategic-game/is-nash.md)

## Proof depends on

None: the solution of the share equations above is linear algebra on this page.

## Sources

- M. Armstrong, "Competition in two-sided markets", *RAND Journal of Economics* 37(3):668–691, 2006, <https://doi.org/10.1111/j.1756-2171.2006.tb00037.x>, Section 4, equations (5)–(7), (9) and the profit expression, pp. 673–674.
