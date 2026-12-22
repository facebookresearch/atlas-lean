# Uniform pricing across the two sides

In the [two-sided Hotelling duopoly](two-sided-hotelling-platform-duopoly.md), suppose
$4 t_1 t_2 > (\alpha_1 + \alpha_2)^2$ and $f_1 = f_2 = f$, and suppose each platform $i$ must charge one price $p^i$ to
both groups, so that its market shares are those of the model at $p_1^i = p_2^i = p^i$ and its profit is
$(p^i - f)(n_1^i + n_2^i)$. Then there is exactly one equilibrium of the game in which each platform chooses its uniform
price to maximize its profit given the other's, and in it both platforms charge

$$p = f + \frac{2 (t_1 t_2 - \alpha_1 \alpha_2)}{t_1 + t_2 + \alpha_1 + \alpha_2}.$$

Each platform's profit in the equilibrium with group-specific prices (with prices $f + t_1 - \alpha_2$ and
$f + t_2 - \alpha_1$) is higher than in this uniform-price equilibrium if and only if

$$(t_1 - t_2)^2 > (\alpha_1 - \alpha_2)^2 .$$

Total demand for platform $i$ is

$$n_1^i + n_2^i = 1 + \tfrac12\, \frac{t_1 + t_2 + \alpha_1 + \alpha_2}{t_1 t_2 - \alpha_1 \alpha_2}\,(p^j - p^i),$$

and $t_1 + t_2 > \alpha_1 + \alpha_2$ under the condition, so the uniform-price game is a symmetric Hotelling-type game
with linear demand. Platform $i$'s profit $(p^i - f)\bigl(1 + k(p^j - p^i)\bigr)$, with $k > 0$ the slope above, is a concave
quadratic $q$ in $p^i$, and $q(p + h) - q(p) = h\,q'(p) - k h^2$ with $q'(p) = 1 + k(p^j - p) - k(p - f)$; completing the square,
$q(p) = q(b) - k(p - b)^2$ with $b = \tfrac12\bigl(f + p^j + 1/k\bigr)$, so the best response to $p^j$ is $b$. The two best
responses have slope $\tfrac12$, so their only intersection is the symmetric one, $p = f + 1/k$, which is the price
displayed. Each platform then earns $(p - f)\cdot 1 = 2D/(t_1 + t_2 + \alpha_1 + \alpha_2)$ with $D = t_1t_2 - \alpha_1\alpha_2$,
against $\tfrac12(t_1 + t_2 - \alpha_1 - \alpha_2)$ with group-specific prices; as $t_1 + t_2 + \alpha_1 + \alpha_2 > 0$, the
second is larger exactly when $(t_1 + t_2)^2 - (\alpha_1 + \alpha_2)^2 > 4t_1t_2 - 4\alpha_1\alpha_2$, that is
$(t_1 - t_2)^2 > (\alpha_1 - \alpha_2)^2$.

## Depends on

- [Two-sided Hotelling duopoly](two-sided-hotelling-platform-duopoly.md)
- [Equilibrium of platform competition with single-homing](single-homing-platform-equilibrium.md)

## Proof depends on

The proof uses the market shares of the two-sided Hotelling duopoly and, for the profit comparison, the equilibrium of platform competition with single-homing, both listed under Depends on, together with:

- [Fermat's theorem at a local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Stationary points of convex functions are global minimizers](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-of-has-fderiv-at-eq-zero.md)

## Sources

- M. Armstrong, "Competition in two-sided markets", *RAND Journal of Economics* 37(3):668–691, 2006, <https://doi.org/10.1111/j.1756-2171.2006.tb00037.x>, Section 4, "Alternative tariffs: uniform prices", equations (14) and (15), p. 676.
