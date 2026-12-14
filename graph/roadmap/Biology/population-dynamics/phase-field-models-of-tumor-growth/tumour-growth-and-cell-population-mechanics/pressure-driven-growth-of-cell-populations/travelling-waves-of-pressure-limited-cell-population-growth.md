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

- Section 1, (2): "the net growth rate $G$ to be a smooth function of $p$ that satisfies the following assumptions $\frac{dG}{dp} < 0$, $G(P) = 0$".
- Section 1, (3): "For simplicity, in this paper we let $\Pi$ be a smooth function of $\rho$ that satisfies the following assumptions $\Pi(0) = 0$, $\frac{d\Pi}{d\rho} > 0$ for $\rho > 0$".
- Section 1, (4): "the following definition of $\Pi(\rho)$, which satisfies assumptions (3): $\Pi(\rho) = K_\gamma\rho^\gamma$ with $\gamma > 1$ and $K_\gamma > 0$".
- Theorem 1, Section 4.1: "Under assumptions (2) and (3), there exists $c > 0$ such that the travelling-wave problem defined by the differential equation (24) subject to conditions (23) admits a nonnegative and nonincreasing solution $\rho$".
- Section 4.1, proof of Theorem 1: "using the strong maximum principle we conclude that $p < P$ in $\mathbb{R}$ and that $p$ cannot have a local minimum in $\mathbb{R}$", and "Since $p \equiv \Pi(\rho)$ and $\Pi$ is a smooth monotonically increasing function of $\rho$, we can then conclude that the cell density $\rho$ is a nonnegative and nonincreasing function as well".
- Section 2: "a discrete-time branching random walk"; Section 3: models of this form "can be derived as formal limits of the branching random walk that underlies our stochastic individual-based model".

## Sources

- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", *Journal of Mathematical Biology* 80 (2020), 343–371, <https://doi.org/10.1007/s00285-019-01391-y>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1812.05872v3. The source does not define a solution of (24); the statement above takes the profile twice continuously differentiable, and writes the left limit $\Pi^{-1}(P)$ as $\rho_M$ with $\Pi(\rho_M) = P$.
- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", arXiv:1812.05872v3 (2019), Section 1 (assumptions (2)–(4)), Section 2 (individual-based model), Section 3 (formal derivation of the continuum model, (18) and (21)), Section 4.1 (Theorem 1 and its proof), <https://doi.org/10.48550/arXiv.1812.05872>.
