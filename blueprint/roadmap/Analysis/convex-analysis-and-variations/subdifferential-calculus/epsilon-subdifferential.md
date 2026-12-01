# ε-subdifferential of a convex function

Let $X$ be a real normed space with dual $X^*$, let $f : X \to (-\infty, \infty]$ be a convex function, finite at $x$, and let $\varepsilon > 0$. The *ε-subdifferential* of $f$ at $x$ is

$$\partial_\varepsilon f(x) = \{x^* \in X^* : f(z) \ge f(x) - \varepsilon + \langle z - x, x^* \rangle \text{ for all } z \in X\}.$$

Its elements are the *ε-subgradients*, or approximate subgradients, of $f$ at $x$. Each $\partial_\varepsilon f(x)$ is a weak\* closed convex subset of $X^*$, it shrinks as $\varepsilon$ decreases, and the intersection over all $\varepsilon > 0$ is the subdifferential $\partial f(x)$. The source works in a real locally convex Hausdorff space; here $X$ is normed, as on the subdifferential page.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions", *Proceedings of the American Mathematical Society* 16(4) (1965), 605–611, <https://doi.org/10.1090/S0002-9939-1965-0178103-8>: Section 3, definition (3.1) and the remarks after it (p. 608).
