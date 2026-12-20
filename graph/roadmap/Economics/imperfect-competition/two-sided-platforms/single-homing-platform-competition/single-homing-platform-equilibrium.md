# Equilibrium of platform competition with single-homing

In the [two-sided Hotelling duopoly](two-sided-hotelling-platform-duopoly.md), suppose

$$4 t_1 t_2 > (\alpha_1 + \alpha_2)^2 .$$

Then there is exactly one equilibrium, and it is symmetric: both platforms charge

$$p_1 = f_1 + t_1 - \alpha_2, \qquad p_2 = f_2 + t_2 - \alpha_1 .$$

In it each platform has half of each group, and each platform's profit is

$$\Pi = \frac{t_1 + t_2 - \alpha_1 - \alpha_2}{2} > 0 .$$

The condition implies $t_1 t_2 > \alpha_1 \alpha_2$, so the market shares of the model are defined. Each platform's
profit is a quadratic function $Q$ of its own prices $(x, y) = (p_1^i, p_2^i)$. With $D = t_1 t_2 - \alpha_1\alpha_2$, which is
positive because $4t_1t_2 > (\alpha_1 + \alpha_2)^2 \ge 4\alpha_1\alpha_2$, its expansion is
$Q(p + h) = Q(p) + \nabla Q(p) \cdot h + Q_2(h)$ with

$$Q_2(h) = -\bigl(t_2 h_1^2 + (\alpha_1 + \alpha_2) h_1 h_2 + t_1 h_2^2\bigr)/(2D),$$

so $\nabla Q(p)$ is its Fréchet derivative and
$|Q_2(h)| \le C\|h\|^2$; the form in brackets is positive definite because $t_1, t_2 > 0$ and
$(\alpha_1 + \alpha_2)^2 < 4t_1t_2$, so $-Q$ is convex and best responses are exactly the solutions of $\nabla Q = 0$:

$$t_2(x - f_1) + \alpha_2(y - f_2) = 2D\,n_1^i, \qquad \alpha_1(x - f_1) + t_1(y - f_2) = 2D\,n_2^i.$$

Subtracting these conditions for the two platforms and using $n_k^A - n_k^B$ from the share formulas gives, for the
differences $\Delta x, \Delta y$ of the two platforms' prices, $3t_2\Delta x + (2\alpha_1 + \alpha_2)\Delta y = 0$ and
$(\alpha_1 + 2\alpha_2)\Delta x + 3t_1\Delta y = 0$, whose determinant $9t_1t_2 - (2\alpha_1 + \alpha_2)(\alpha_1 + 2\alpha_2)$
exceeds

$$\tfrac94(\alpha_1 + \alpha_2)^2 - (2\alpha_1 + \alpha_2)(\alpha_1 + 2\alpha_2) = \tfrac14(\alpha_1 - \alpha_2)^2 \ge 0,$$

so every equilibrium is symmetric. With shares $\tfrac12$ the conditions have the unique solution
$x - f_1 = t_1 - \alpha_2$, $y - f_2 = t_2 - \alpha_1$ (their determinant is $D \ne 0$), and the profit is
$\tfrac12(t_1 + t_2 - \alpha_1 - \alpha_2)$, positive because $t_1 + t_2 \ge 2\sqrt{t_1t_2} > |\alpha_1 + \alpha_2|$. These are the
first-order conditions, which admit no asymmetric solution; in a symmetric equilibrium they read
$p_1 = f_1 + t_1 - (\alpha_2/t_2)(\alpha_1 + p_2 - f_2)$ and $p_2 = f_2 + t_2 - (\alpha_1/t_1)(\alpha_2 + p_1 - f_1)$.

## Depends on

- [Two-sided Hotelling duopoly](two-sided-hotelling-platform-duopoly.md)

## Proof depends on

The proof uses the market shares and profits of the two-sided Hotelling duopoly, listed under Depends on, together with:

- [Fermat's theorem in normed spaces](../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md)
- [Stationary points of convex functions are global minimizers](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md)

## Sources

- M. Armstrong, "Competition in two-sided markets", *RAND Journal of Economics* 37(3):668–691, 2006, <https://doi.org/10.1111/j.1756-2171.2006.tb00037.x>, Section 4: condition (8), the concavity and first-order conditions (10), Proposition 2 with
  equation (12), and the profit (13), pp. 674–675.
