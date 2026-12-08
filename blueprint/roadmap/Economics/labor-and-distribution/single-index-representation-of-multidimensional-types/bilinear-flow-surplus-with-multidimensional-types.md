
# Bilinear flow surplus with multidimensional skills and job attributes

Workers have skill bundles $x \in \mathcal X = \prod_{k=1}^{X} [0, \bar x_k]$ and jobs have attribute bundles $y \in \mathcal Y = \prod_{j=1}^{Y} [\underline y_j, \bar y_j]$, with $X, Y \ge 1$, $\bar x_k \in (0, \infty]$ and $0 \le \underline y_j < \bar y_j \le \infty$, where an infinite upper bound means the interval is unbounded above. Output in a match is bilinear,

$$p(x, y) = (x + a)^\top Q\, y = \sum_{k=1}^{X} \sum_{j=1}^{Y} q_{kj}\,(x_k + a_k)\, y_j,$$

for a fixed $X \times Y$ matrix $Q = (q_{kj})$ and a fixed vector $a \in (0, \infty)^{X}$; the income flow of a nonemployed worker is linear, $p_0(x) = (x + a)^\top Q\, b$ for a fixed $b \in \mathbb R^{Y}$; and for some attribute $j$ the marginal product $\partial p(x, y)/\partial y_j = \sum_k q_{kj}(x_k + a_k)$ is positive for all $x \in \mathcal X$. The *flow surplus* of a match is then

$$\xi(x, y) = p(x, y) - p_0(x) = (x + a)^\top Q\,(y - b).$$

The heterogeneity has a *single-index representation* if there are twice-differentiable functions $\tilde\xi \colon \mathbb R^2 \to \mathbb R$, $I \colon \mathbb R_+^{X} \to \mathbb R$ and $J \colon \mathbb R_+^{Y} \to \mathbb R$ such that $\xi(x, y) = \tilde\xi(I(x), J(y))$ for all $(x, y) \in \mathcal X \times \mathcal Y$: skill and attribute bundles can be collapsed into scalar indices without changing the surplus of any match. The page takes real-valued indices; the source writes their codomains as half-lines.

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Remarks

Lindenlaub and Postel-Vinay (2023, p. 3524) define a single-index representation using twice-differentiable functions $I \colon \mathbb R_+^{X} \to \mathbb R_+$ and $J \colon \mathbb R_+^{Y} \to \mathbb R_+$.

## Sources
- I. Lindenlaub and F. Postel-Vinay, "Multidimensional sorting under random search", *Journal of Political Economy* 131(12):3497–3539, 2023, <https://doi.org/10.1086/725362>: journal p. 3506 (the flow surplus and the nonemployment income $p_0$), Assumption 1 (a)–(c) and the surplus formula after it (pp. 3511–3513), and p. 3524 (the definition of a single-index representation).
