# Discrimination with a bounded price difference

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), suppose that
both discriminatory prices exist and lie on opposite sides of the uniform price, so that $p_w^* < \bar p < p_s^*$ for the
weak market $w$ and the strong market $s$. For a *degree of discrimination* $r \ge 0$, the firm chooses prices
$(p_w, p_s) \in J \times J$ to maximize total profit $\pi_w(p_w) + \pi_s(p_s)$ subject to the constraint
$p_s - p_w \le r$. When this problem has exactly one solution, it is written $(p_w(r), p_s(r))$, and the social welfare
there, consumer surplus plus profit summed over the two markets, is written $W(r)$, with

$$W(r) = \sum_{k \in \{w, s\}} \bigl(CS_k(p_k(r)) + \pi_k(p_k(r))\bigr)$$

whenever $q_k$ is integrable on $[p_k(r), \infty)$ for both markets.

Put $r^* = p_s^* - p_w^* > 0$. For every $r \ge r^*$ the problem has the unique solution $(p_w^*, p_s^*)$: this pair is
feasible, and it is the unique maximizer of $\pi_w(p_w) + \pi_s(p_s)$ over all of $J \times J$, because each
$\pi_k$ is maximized on $J$ only at $p_k^*$. The constraint thus restricts the firm only when $r < r^*$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)

## Proof depends on

None.

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II (the firm maximizes profit subject
  to $p_s - p_w \le r$ with $r \ge 0$ the degree of discrimination allowed, $r^* = p_s^* - p_w^*$, and for $r > r^*$
  the prices remain at the discriminatory levels).
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
