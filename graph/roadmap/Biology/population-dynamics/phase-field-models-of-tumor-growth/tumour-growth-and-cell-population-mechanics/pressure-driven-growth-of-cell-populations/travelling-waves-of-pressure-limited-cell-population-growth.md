# Travelling waves of pressure-limited cell population growth

**Model.** Let $\rho(t,x) \ge 0$ be a cell density that moves down gradients of the cell pressure $p = \Pi(\rho)$ (Darcy's law with mobility $\mu > 0$) and grows at a pressure-dependent net rate $G(p)$:

$$\partial_t\rho - \mu\,\operatorname{div}(\rho\nabla p) = G(p)\,\rho.$$

Assume that $G$ is a smooth function of $p$ and $\Pi$ a smooth function of $\rho$ with

$$G'(p) < 0 \ \text{ for all real } p, \quad G(P) = 0 \qquad\text{and}\qquad \Pi(0) = 0, \quad \Pi'(\rho) > 0 \ \text{ for } \rho > 0,$$

where $P > 0$ is the homeostatic pressure at which cell death balances division, and fix a density $\rho_M > 0$ satisfying $\Pi(\rho_M) = P$.

**Theorem.** In one space dimension there exists a speed $c > 0$ and a nonnegative, nonincreasing, twice continuously differentiable profile $\rho(z)$, $z = x - ct$, solving

$$-c\,\rho' - \mu\,(\rho\, p')' = G(p)\,\rho, \qquad p = \Pi(\rho),$$

with $\rho(z) \to \rho_M$ as $z \to -\infty$ and $\rho(z) \to 0$ as $z \to +\infty$. The invading population is thus a front connecting the homeostatic density behind it to empty space ahead of it.

## Remarks

The source's claims beyond the statement above.

- Section 1, (2): the net growth rate $G$ is a smooth function of $p$ with $\frac{dG}{dp} < 0$ and $G(P) = 0$.
- Section 1, (3): for simplicity, $\Pi$ is a smooth function of $\rho$ with $\Pi(0) = 0$ and $\frac{d\Pi}{d\rho} > 0$ for $\rho > 0$.
- Section 1, (4): after Perthame et al., the choice $\Pi(\rho) = K_\gamma\rho^\gamma$ with $\gamma > 1$ and $K_\gamma > 0$ meets assumptions (3).
- Theorem 1, Section 4.1: under (2) and (3), some $c > 0$ makes the travelling-wave problem given by the differential equation (24) with conditions (23) have a nonnegative solution $\rho$ that does not increase.
- Section 4.1, proof of Theorem 1: by the strong maximum principle, $p < P$ in $\mathbb{R}$ and $p$ has no local minimum in $\mathbb{R}$; then, because $p \equiv \Pi(\rho)$ with $\Pi$ smooth and monotonically increasing in $\rho$, the cell density $\rho$, too, is nonnegative and does not increase.
- Section 2: the individual-based model is a branching random walk in discrete time; Section 3: models of this form are formally limits of the branching random walk on which the stochastic individual-based model rests.

## Sources

- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", *Journal of Mathematical Biology* 80 (2020), 343–371, <https://doi.org/10.1007/s00285-019-01391-y>. The refereed version of the preprint cited next. Locators are those of arXiv:1812.05872v3. The source does not define a solution of (24); the statement above takes the profile twice continuously differentiable, and writes the left limit $\Pi^{-1}(P)$ as $\rho_M$ with $\Pi(\rho_M) = P$.
- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", arXiv:1812.05872v3 (2019), Section 1 (assumptions (2)–(4)), Section 2 (individual-based model), Section 3 (formal derivation of the continuum model, (18) and (21)), Section 4.1 (Theorem 1 and its proof), <https://doi.org/10.48550/arXiv.1812.05872>.
