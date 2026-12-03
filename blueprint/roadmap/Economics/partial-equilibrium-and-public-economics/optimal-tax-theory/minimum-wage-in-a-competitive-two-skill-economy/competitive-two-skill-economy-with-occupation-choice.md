# The competitive two-skill economy with occupation choice

*Production.* A consumption good is produced from $h_1$ low-skilled and $h_2$ high-skilled workers by a production function
$F(h_1, h_2)$ with constant returns to scale, assumed differentiable. Firms are perfectly competitive, take wages $(w_1, w_2)$ as given and
choose $(h_1, h_2)$ to maximize profit $\Pi = F(h_1, h_2) - w_1 h_1 - w_2 h_2$.

*Workers.* A unit mass of individuals each chooses one occupation $i \in \{0, 1, 2\}$: not working, low-skilled work or high-skilled work. An
individual has costs of work $\theta = (\theta_1, \theta_2)$, distributed with cumulative distribution function $H$ on a support $\Theta$, and
$\theta_0 = 0$. The government observes only the earnings outcome $0$, $w_1$ or $w_2$ and levies a tax $T_i$ on outcome $i$, so that disposable
income is $c_i = w_i - T_i$ with $w_0 = 0$. An individual chooses an occupation $i$ maximizing $u_i = c_i - \theta_i$; $\Theta_i$ is the set of
individuals for whom $i$ is such a choice, and the aggregate supply of occupation $i$ is $h_i(c) = |\Theta_i|$, the $H$-measure of $\Theta_i$, for
$c = (c_0, c_1, c_2)$. The model assumes $H$ regular enough that each $h_i(c)$ is smooth.

*Equilibrium.* Given taxes $(T_0, T_1, T_2)$, a competitive equilibrium is $(h_1, h_2, w_1, w_2)$ such that $w_i = \partial F/\partial h_i(h_1, h_2)$
for $i = 1, 2$ (the firms' first-order conditions) and $h_1$, $h_2$ are the supplies $h_i(c)$ at $c_i = w_i - T_i$. Only equilibria with
$w_1 < w_2$ are considered.

*Government.* The budget constraint is $h_0 c_0 + h_1 c_1 + h_2 c_2 \le h_1 w_1 + h_2 w_2$, where $h_0 = 1 - h_1 - h_2$, and $\lambda > 0$ is a given number,
which the source reads as the multiplier of this constraint in the government's problem. Social welfare is

$$SW = (1 - h_1 - h_2) G(c_0) + \int_{\Theta_1} G(c_1 - \theta_1)\,dH(\theta) + \int_{\Theta_2} G(c_2 - \theta_2)\,dH(\theta)$$

for an increasing,
concave $G$, and the social marginal welfare weights are $g_0 = G'(c_0)/\lambda$ and $g_i = \int_{\Theta_i} G'(c_i - \theta_i)\,dH(\theta)/(\lambda h_i)$ for
$i = 1, 2$ with $h_i > 0$.

*Minimum wage.* A minimum wage $\bar w$ constrains the low-skilled wage, $w_1 \ge \bar w$. Employers cannot be forced to hire or lay off workers,
so in the model low-skilled employment is always the firms' labor demand at the prevailing wages.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- David Lee and Emmanuel Saez, "Optimal minimum wage policy in competitive labor markets", *Journal of Public Economics* 96(9–10) (2012), 739–749, <https://doi.org/10.1016/j.jpubeco.2012.06.001>, Section 2.1 (production and the first-order conditions (1)), Section 2.2 (occupations, costs of work, taxes on outcomes, utility,
  supply and its smoothness), Section 2.3 (the competitive equilibrium, $w_1 < w_2$, and the statement that the demand equation always holds),
  Section 2.4 (the budget constraint (3), its multiplier, social welfare (4) and the welfare weights) and Section 3 (the minimum wage).
