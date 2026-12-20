# ε-subdifferential of a convex function

Let $E$ be a real normed space, let
$f : E \to [-\infty, +\infty]$ be a function with values in the extended reals, let $x \in E$, and
let $\varepsilon$ be a real number. When $f(x)$ is finite, the ε-subdifferential of $f$ at $x$ is
the set

$$\partial_\varepsilon f(x) = \{x^* : f(z) \ge f(x) - \varepsilon + x^*(z - x)
\text{ for all } z \in E\}$$

of continuous real linear functionals $x^*$ on $E$, the ε-subgradients of $f$ at $x$. When
$f(x)$ is $-\infty$ or $+\infty$, the set is empty. The definition requires neither convexity of
$f$ nor $\varepsilon > 0$.

## Sources

- For the inequality defining ε-subgradients (also called approximate subgradients here) and the empty set at infinite values, see [A. Hantoute, M. A. López and C. Zălinescu, *Subdifferential calculus rules in convex analysis: a unifying approach via pointwise supremum functions*, SIAM J. Optim. 19(2) (2008) (University of Alicante copy, Section 2, pp. 866, 868) (not read; unverified)](<https://rua.ua.es/server/api/core/bitstreams/31efa132-2d6b-4a33-b577-9771c75b67eb/content>). There the space is real, locally convex and Hausdorff, $f$ is convex and $\varepsilon \ge 0$. Here $E$ is normed, $f$ need not be convex and $\varepsilon$ is any real number.
- For the ε-subdifferential, see also [A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*, Proc. Amer. Math. Soc. 16(4) (1965) (Section 3, definition (3.1) and the following remarks, p. 608) (not read; unverified)](<https://doi.org/10.1090/S0002-9939-1965-0178103-8>).
