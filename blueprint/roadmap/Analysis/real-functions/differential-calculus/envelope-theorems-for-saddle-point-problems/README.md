# Envelope theorems for saddle-point problems

Let $X$, $Y$ be nonempty sets and $f : X \times Y \times [0,1] \to \mathbb{R}$ with $f(x,y,\cdot)$ absolutely continuous for every $(x,y)$, a saddle point at almost every $t$, and $|f_t(x,y,t)| \le b(t)$ for an integrable $b$. Then the saddle value $V(t) = \sup_x \inf_y f(x,y,t)$ is absolutely continuous; and if moreover $X$ and $Y$ are topological spaces with countable bases, $f_t$ is continuous in $x$ and in $y$, and the family $\{f(x,y,\cdot)\}$ is equidifferentiable, then $V(t) = V(0) + \int_0^t f_t(x^*(s),y^*(s),s)\,ds$ along every selection of saddle points.

## Idea

A saddle point sandwiches the saddle value between the payoffs of two one-sided deviations, so the envelope arguments for maximization apply from above and from below. The integral formula needs topology on the strategy sets, unlike its maximization counterpart, because the two sides of the sandwich use different selection points. On compact sets with continuous derivatives the one-sided derivatives are max-min and min-max values of $f_t$ over the saddle set, and applied to the Lagrangian of a concave program with a parameterized constraint they give the derivative of the value through the Lagrange multipliers.

## Statements

- [Integral envelope formula for saddle values](integral-envelope-formula-for-saddle-values.md): the main statement.
- [Saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md): the zero-sum game model, its optimal sets and value over the reals.
- [Saddle point on a product of sets](saddle-point-on-a-product-of-sets.md): the generic saddle-point predicate, as in Mathlib.
- [The topological assumptions cannot be dropped from the saddle-value integral formula](topological-assumptions-cannot-be-dropped-for-saddle-values.md): a counterexample without the topological hypotheses.
- [Directional derivatives of saddle values on compact sets](directional-derivatives-of-saddle-values-on-compact-sets.md): one-sided derivatives as max-min values.
- [Envelope theorem for parameterized constraints](envelope-theorem-for-parameterized-constraints.md): the application to concave programs through the Lagrangian.

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Sections 3.4–3.5 (Theorems 4–5, Example 4 and Corollary 5, pp. 594–598).
