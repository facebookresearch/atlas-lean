# Composable alleviation costs are exponential in the probability

Let $\tau : [0, 1] \to [0, 1)$ be the cost of alleviating a catastrophe by probability $p$, as in [optimal partial alleviation](optimal-partial-alleviation-and-kuhn-tucker-conditions.md), with $K(p) = (1 - \tau(p))^{1-\eta} - 1$ and $k(p) = \log(1 + K(p))$ for the risk-aversion coefficient $\eta > 1$. Suppose that $\tau$ is monotone and that alleviating by $p$ and then by $q$ costs as much as alleviating by $p + q$ in one go:

$$
(1 - \tau(p))(1 - \tau(q)) = 1 - \tau(p + q) \qquad \text{whenever } p, q \ge 0 \text{ and } p + q \le 1.
$$

**Theorem.** For every $p \in [0, 1]$,

$$
\tau(p) = 1 - (1 - \tau(1))^p, \qquad 1 + K(p) = (1 + K(1))^p, \qquad k(p) = p\, k(1).
$$

**Proof.** Put $h(x) = \log(1 - \tau(x))$, which is finite because $\tau < 1$. Then $h$ is monotone, and the assumption reads $h(p + q) = h(p) + h(q)$ whenever $p, q \ge 0$ and $p + q \le 1$. Taking $p = q = 0$ gives $h(0) = 0$. By induction, $h(mx) = m\,h(x)$ for every integer $m \ge 1$ with $mx \le 1$. For an integer $n \ge 1$, $h(1) = n\,h(1/n)$, so $h(m/n) = m\,h(1/n) = (m/n)\,h(1)$ for $0 \le m \le n$. Thus $h(r) = r\,h(1)$ for every rational $r \in [0, 1]$.

Let $x \in [0, 1]$. Suppose first that $h$ is nondecreasing. For rationals $r \le x \le r'$ in $[0, 1]$, $r\,h(1) = h(r) \le h(x) \le h(r') = r'\,h(1)$. Letting $r \uparrow x$ and $r' \downarrow x$ through rationals in $[0, 1]$ gives $h(x) = x\,h(1)$. If instead $h$ is nonincreasing, apply the same argument to $-h$.

So $1 - \tau(x) = e^{x h(1)} = (1 - \tau(1))^x$. Raising to the power $1 - \eta$ gives $1 + K(x) = \big((1 - \tau(1))^{1-\eta}\big)^x = (1 + K(1))^x$, and taking logarithms gives $k(x) = x\,k(1)$.

With these costs the functions $k_j$ of the optimal-alleviation problem are linear, $k_j(p) = p\,k_j$ with $k_j = \log(1 + K_j(1))$, and so convex and differentiable with constant derivative $k_j$.

## Depends on

- [Optimal partial alleviation: the Kuhn–Tucker conditions](optimal-partial-alleviation-and-kuhn-tucker-conditions.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section IV.A.2, "Alternative 2: A benchmark functional form for $k_i(p)$": the composition property, the cost form $\tau_i(p) = 1 - (1 - \tau_i)^p$ with $1 + K_i(p) = (1 + K_i)^p$, equation (22), and footnote 15 (Cauchy's functional equation, using that $\tau_i$ and hence $h$ is monotone) (accepted manuscript, PDF page 26, printed page 24). The source states the composition property for all $p, q$; here it is required only when $p + q \le 1$, the range where costs are defined.
