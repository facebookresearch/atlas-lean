# Travelling waves of pressure-limited cell population growth

**Model.** Let $\rho(t,x) \ge 0$ be a cell density that moves down gradients of the cell pressure $p = \Pi(\rho)$ (Darcy's law with mobility $\mu > 0$) and grows at a pressure-dependent net rate $G(p)$:

$$\partial_t\rho - \mu\,\operatorname{div}(\rho\nabla p) = G(p)\,\rho.$$

Assume that $G$ is a smooth function of $p$ and $\Pi$ a smooth function of $\rho$ with

$$G'(p) < 0, \quad G(P) = 0 \qquad\text{and}\qquad \Pi(0) = 0, \quad \Pi'(\rho) > 0 \ \text{ for } \rho > 0,$$

where $P > 0$ is the homeostatic pressure at which cell death balances division. The two conditions on $\Pi$ hold for $\Pi(\rho) = K_\gamma\rho^\gamma$ with $\gamma > 1$ and $K_\gamma > 0$.

**Theorem.** In one space dimension there exists a speed $c > 0$ and a nonnegative, nonincreasing, twice continuously differentiable profile $\rho(z)$, $z = x - ct$, solving

$$-c\,\rho' - \mu\,(\rho\, p')' = G(p)\,\rho, \qquad p = \Pi(\rho),$$

with $\rho(z) \to \Pi^{-1}(P)$ as $z \to -\infty$ and $\rho(z) \to 0$ as $z \to +\infty$. The invading population is thus a front connecting the homeostatic density behind it to empty space ahead of it.

## Remarks

**The source's version.** Chaplain, Lorenzi and Macfarlane assume "the net growth rate $G$ to be a smooth function of $p$ that satisfies the following assumptions $\frac{dG}{dp} < 0$, $G(P) = 0$" (2), and write: "For simplicity, in this paper we let $\Pi$ be a smooth function of $\rho$ that satisfies the following assumptions $\Pi(0) = 0$, $\frac{d\Pi}{d\rho} > 0$ for $\rho > 0$" (3) (Section 1). They state: "Under assumptions (2) and (3), there exists $c > 0$ such that the travelling-wave problem defined by the differential equation (24) subject to conditions (23) admits a nonnegative and nonincreasing solution $\rho$" (Theorem 1, Section 4.1).

They do not define a solution of (24); their proof treats it as a classical one, working with $p''$ at a critical point of $p$ and "using the strong maximum principle we conclude that $p < P$ in $\mathbb{R}$ and that $p$ cannot have a local minimum in $\mathbb{R}$", then "Since $p \equiv \Pi(\rho)$ and $\Pi$ is a smooth monotonically increasing function of $\rho$, we can then conclude that the cell density $\rho$ is a nonnegative and nonincreasing function as well" (Section 4.1, proof of Theorem 1), and their formal derivation of the model from the individual-based model assumes, for the cell densities $\rho_h(t, x)$ of that derivation, "$\rho_h \in C^2(\mathbb{R}_+ \times \mathbb{R})$" (Section 3, (18)).

They recall, after Perthame et al., "the following definition of $\Pi(\rho)$, which satisfies assumptions (3): $\Pi(\rho) = K_\gamma\rho^\gamma$ with $\gamma > 1$ and $K_\gamma > 0$" (Section 1, (4)); see the Expansion on its regularity.

They obtain the continuum model formally, in the limit of small time and space steps, from an individual-based model in which cells on a lattice divide or die with probabilities set by $G$ at the local pressure and perform a random walk biased down pressure differences, "a discrete-time branching random walk" (Section 2): models of this form "can be derived as formal limits of the branching random walk that underlies our stochastic individual-based model" (Section 3), letting the time step and the lattice spacing tend to $0$ under a parabolic scaling, their (21).

## Expansion

Writing the equation in terms of $p$ turns it into a degenerate (porous-medium type) reaction–diffusion equation, since the effective diffusivity $\mu\rho\Pi'(\rho)$ vanishes at $\rho = 0$, and the travelling-wave problem reduces to an ODE for the pressure profile connecting the homeostatic pressure $P$ to $0$. Simulations of the individual-based model and of the PDE agree closely on the travelling front; differences appear near sharp transitions from high to low density, where demographic extinction in the stochastic model matters. In the incompressible limit $\gamma \to \infty$ such models converge to Hele-Shaw free-boundary problems.

Derived here, not stated in the source: the example $K_\gamma\rho^\gamma$ is smooth at $\rho = 0$ only for integer $\gamma$. For non-integer $\gamma > 1$, the function $\rho \mapsto K_\gamma\rho^\gamma$ on $[0, \infty)$ has continuous derivatives up to order $\lfloor\gamma\rfloor$, all vanishing at $0$, while its derivative of order $\lfloor\gamma\rfloor + 1$, $K_\gamma\gamma(\gamma - 1)\cdots(\gamma - \lfloor\gamma\rfloor)\rho^{\gamma - \lfloor\gamma\rfloor - 1}$, is unbounded near $0$; so it satisfies $\Pi(0) = 0$ and $\Pi' > 0$ on $(0, \infty)$ without being smooth, while for integer $\gamma \ge 2$ it is a monomial and smooth. A classical solution of the travelling-wave equation is twice continuously differentiable, which is how the statement above states the profile. Indeed, let $\rho$ be continuously differentiable with $\rho p'$ differentiable and the equation holding at every $z$; by the source's proof, $0 < p(z) < P$ for all $z$ (their (28)), so $\rho > 0$. The equation gives $\mu(\rho p')' = -c\rho' - G(p)\rho$, which is continuous, so $\rho p'$ is continuously differentiable, and so is $p' = (\rho p')/\rho$; thus $p$ is twice continuously differentiable. As $\Pi$ is smooth with $\Pi' > 0$ on $(0, \infty)$, its inverse is smooth on $(0, P)$, where $p$ takes its values, and $\rho = \Pi^{-1} \circ p$ is twice continuously differentiable.

## Sources

- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", *Journal of Mathematical Biology* 80 (2020), 343–371, <https://doi.org/10.1007/s00285-019-01391-y>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1812.05872v3.
- M. A. J. Chaplain, T. Lorenzi and F. R. Macfarlane, "Bridging the gap between individual-based and continuum models of growing cell populations", arXiv:1812.05872v3 (2019), Section 1 (assumptions (2)–(4)), Section 2 (individual-based model), Section 3 (formal derivation of the continuum model, (18) and (21)), Section 4.1 (Theorem 1 and its proof), <https://doi.org/10.48550/arXiv.1812.05872>.
