# Debreu's orthogonal decomposition of excess demand on compact price sets

On any compact subset $S_\varepsilon = \{p \in S_{++}^{\ell-1} : p_k \ge \varepsilon\}$ of the strictly positive unit sphere, any continuous function $f : S_\varepsilon \to \mathbb{R}^\ell$ satisfying Walras' law splits into $\ell$ ray-aligned components $f_i(p) = \beta_i(p)(e_i - (p \cdot e_i)p)$ each satisfying Walras' law and strict revealed preference.

Let $\ell \ge 2$, let $\varepsilon \in (0, 1 / \sqrt{\ell})$, let $S_\varepsilon = \{p \in S_{++}^{\ell - 1} : p_k \ge \varepsilon\}$, and let $f = (f^{(1)}, \dots, f^{(\ell)})$ map $S_\varepsilon$ continuously into $\mathbb{R}^\ell$ with $p \cdot f(p) = 0$ for every $p \in S_\varepsilon$. Let $e_1, \dots, e_\ell$ denote the standard basis vectors of $\mathbb{R}^\ell$.

**Lemma (Debreu 1974).** There exists a constant $\theta > 0$ such that the shifted vector field $g(p) = f(p) + \theta p$ has strictly positive coordinates $\beta_i(p) = f^{(i)}(p) + \theta p_i > 0$ for every $p \in S_\varepsilon$ and $i \in \{1, \dots, \ell\}$. Setting

$$
f_i(p) = \beta_i(p) \bigl(e_i - (p \cdot e_i) p\bigr), \qquad i = 1, \dots, \ell,
$$

defines $\ell$ continuous vector fields $f_i : S_\varepsilon \to \mathbb{R}^\ell$ satisfying:

1. $p \cdot f_i(p) = 0$ for all $p \in S_\varepsilon$ and all $i$;
2. $\sum_{i=1}^{\ell} f_i(p) = f(p)$ for all $p \in S_\varepsilon$;
3. for every $p, q \in S_\varepsilon$ with $p \neq q$, $p \cdot f_i(q) \le 0$ implies $q \cdot f_i(p) > 0$ (strict weak axiom of revealed preference holds for each component $f_i$ on $S_\varepsilon$).

**Proof sketch.** Since $S_\varepsilon$ is compact and $p_i \ge \varepsilon > 0$ on $S_\varepsilon$, choosing $\theta > \max_{p \in S_\varepsilon, i} |f^{(i)}(p)| / \varepsilon$ makes $\beta_i(p) > 0$. Summing $f_i(p)$ gives

$$
\sum_{i=1}^{\ell} \beta_i(p) e_i - \Bigl(\sum_{i=1}^{\ell} \beta_i(p) p_i\Bigr) p = (f(p) + \theta p) - \bigl(p \cdot f(p) + \theta \|p\|_2^2\bigr) p = f(p)
$$

since $p \cdot f(p) = 0$ and $\|p\|_2 = 1$. For $p \neq q$ on the unit sphere, $c = p \cdot q \in (0, 1)$, so $p \cdot f_i(q) \le 0$ gives $p_i \le c q_i$, and hence

$$
q \cdot f_i(p) = \beta_i(p)(q_i - c p_i) \ge \beta_i(p) q_i (1 - c^2) > 0.
$$

## Depends on

- [Axioms of aggregate excess demand on strictly positive prices](excess-demand-axioms-on-positive-prices.md)

## Proof depends on

- [Axioms of aggregate excess demand on strictly positive prices](excess-demand-axioms-on-positive-prices.md)

## Sources

- Gerard Debreu, "Excess demand functions", *Journal of Mathematical Economics* 1(1):15–21, 1974, [doi:10.1016/0304-4068(74)90032-9](https://doi.org/10.1016/0304-4068(74)90032-9), Section 2 (pp. 16–18).
