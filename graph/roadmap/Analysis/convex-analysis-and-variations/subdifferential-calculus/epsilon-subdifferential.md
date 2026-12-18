# ε-subdifferential of a convex function

Let $X$ be a real normed space with dual $X^*$, let $f : X \to [-\infty, +\infty]$, let $x \in X$
and let $\varepsilon$ be a real number. When $f(x)$ is finite, the *ε-subdifferential* of $f$ at
$x$ is

$$\partial_\varepsilon f(x) = \{x^* \in X^* : f(z) \ge f(x) - \varepsilon + \langle z - x, x^* \rangle \text{ for all } z \in X\};$$

when $f(x)$ is $-\infty$ or $+\infty$, it is empty. Neither convexity of $f$ nor $\varepsilon > 0$
is required. Its elements are the *ε-subgradients*, or approximate subgradients, of $f$ at $x$.
The source works in a real locally convex Hausdorff space; here $X$ is normed, as on the
subdifferential page.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions", *Proceedings of the American Mathematical Society* 16(4) (1965), 605–611, <https://doi.org/10.1090/S0002-9939-1965-0178103-8>: Section 3, definition (3.1) and the remarks after it (p. 608).
