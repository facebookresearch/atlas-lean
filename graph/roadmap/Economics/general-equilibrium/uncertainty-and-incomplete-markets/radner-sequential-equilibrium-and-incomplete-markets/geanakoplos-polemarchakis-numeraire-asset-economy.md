# Geanakoplos–Polemarchakis economy with numeraire assets

The economy of Geanakoplos and Polemarchakis has spot markets for goods in finitely many states and real assets paying in each state's numeraire good; its competitive equilibria let households choose portfolios and consumption, its spot-market equilibria fix the portfolios, and an allocation is constrained suboptimal when a reallocation of assets alone, with spot markets re-clearing, gives a Pareto improvement.

**Economy.** There are states $s \in S = \{0, 1, \dots, S\}$, goods $\ell \in L = \{0, 1, \dots, L\}$ in each state, good $0(s)$ being the numeraire in state $s$, and households $h \in H = \{0, 1, \dots, H\}$. A consumption plan is $x = (x(s))_{s \in S} \in \mathbb{R}_+^{(S+1)(L+1)}$. Household $h$ has a utility function $W^h : \mathbb{R}_+^{(S+1)(L+1)} \to \mathbb{R} \cup \{-\infty\}$ and an endowment $e^h \in \mathbb{R}_+^{(S+1)(L+1)}$. Assets $a \in A = \{0, 1, \dots, A\}$ pay $r_a(s) \in \mathbb{R}$ units of the numeraire in state $s$; $r(s) = (r_a(s))_{a \in A}$, and $R = (r_a(s))$ is the $(S + 1) \times (A + 1)$ return matrix. A portfolio is $y \in \mathbb{R}^{A+1}$, with no restriction on short sales. The asset market is **complete** if $R$ has full row rank and **incomplete** otherwise.

**Budget sets.** At asset prices $q \in \mathbb{R}^{A+1}$ and commodity prices $p = (p(s))_{s \in S} \in \mathbb{R}_+^{(S+1)(L+1)}$,

$$
B^h(q, p) = \bigl\{(y, x) \in \mathbb{R}^{A+1} \times \mathbb{R}_+^{(S+1)(L+1)} : q \cdot y = 0 \text{ and } p(s) \cdot (x(s) - e^h(s)) \le p_0(s)\, (r(s) \cdot y) \text{ for all } s \in S\bigr\},
$$

and, for a fixed portfolio $y^h$, $B^h(p; y^h) = \{x \in \mathbb{R}_+^{(S+1)(L+1)} : p(s) \cdot (x(s) - e^h(s)) \le p_0(s)\, (r(s) \cdot y^h) \text{ for all } s \in S\}$.

**Allocations and equilibria.** A commodity allocation is $x = (x^h)_{h \in H}$ with $\sum_{h \in H} (x^h - e^h) \le 0$, a portfolio allocation is $y = (y^h)_{h \in H}$ with $\sum_{h \in H} y^h = 0$, and an allocation is a pair $(y, x)$.
- A **competitive equilibrium** is $(q, p, y, x)$ with $\sum_{h \in H} (x^h_\ell(s) - e^h_\ell(s)) = 0$ whenever $p_\ell(s) > 0$, and $(y^h, x^h)$ maximal for $W^h$ in $B^h(q, p)$ for every $h \in H$.
- For a portfolio allocation $y$, a **spot market competitive equilibrium** is $(p, x)$ with $\sum_{h \in H} (x^h_\ell(s) - e^h_\ell(s)) = 0$ whenever $p_\ell(s) > 0$, and $x^h$ maximal for $W^h$ in $B^h(p; y^h)$ for every $h \in H$.

**Constrained suboptimality.** An allocation $(y, x)$ is **constrained suboptimal** if there are a commodity allocation $x'$ with $W^h(x'^h) \ge W^h(x^h)$ for all $h \in H$, with some strict inequality, and a price vector $p'$ and a portfolio allocation $y'$ such that $(p', x')$ is a spot market competitive equilibrium for $y'$.

**Space of economies and generic sets.** An economy is a pair $(e, W)$ of endowments and utilities in $E = I \times \mathcal{W}^{H+1}$, where $I \subset \mathbb{R}^{(S+1)(L+1)(H+1)}$ is an open bounded set of endowment allocations whose closure lies in the interior of the positive orthant. In this formulation the household utilities are parametrised injectively by a Hausdorff, second-countable smooth manifold modelled on a finite-dimensional real Euclidean space. At each parameter there is a positive radius such that adding any state-separable polynomial with constant, linear and quadratic coefficient arrays each of supremum norm below that radius gives another utility in the family, with equality on every consumption plan. A set of economies is **generic** if it is open and dense and, for every choice of one chart centre per household, the part of its complement in the product of the endowment domain and those charts' sources has Lebesgue-null image under the endowment and utility coordinates.

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007); Cowles Foundation Discussion Paper 764 (1985), Section 1 (pp. 7–10), Section 4 and Section 5.
