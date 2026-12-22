# Brøndsted–Rockafellar theorem: subdifferentiability on a dense set

Let $X$ be a real Banach space and let $f : X \to (-\infty, \infty]$ be convex, lower semicontinuous and proper (not identically $+\infty$). Write $\operatorname{dom} f = \{x : f(x) < \infty\}$ and $\operatorname{dom} \partial f = \{x : \partial f(x) \ne \varnothing\}$, and let $\tilde f = f$ on $\operatorname{dom} \partial f$ and $\tilde f = +\infty$ elsewhere. Then

$$f(y) = \liminf_{x \to y} \tilde f(x) \quad \text{for every } y \in X.$$

In particular $\operatorname{dom} \partial f$ is dense in $\operatorname{dom} f$: every point of the domain is a limit of points where $f$ has a subgradient, along which the values of $f$ converge.

## Depends on

- [Subdifferential of a convex function](convex-subdifferential.md)

## Proof depends on

- [Brøndsted–Rockafellar approximation of ε-subgradients](brondsted-rockafellar-approximation.md)
- [ε-subgradients of a lower semicontinuous convex function exist](epsilon-subdifferential-is-nonempty.md)

## Sources

- A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions", *Proceedings of the American Mathematical Society* 16(4) (1965), 605–611, <https://doi.org/10.1090/S0002-9939-1965-0178103-8>: condition (A) (p. 605), Section 4, Theorem 2, first part, and the proof of (A) (pp. 609–610). Read in the published offprint.
