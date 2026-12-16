# Chyzak's holonomic creative telescoping algorithm in Ore algebras

Chyzak's algorithm generalizes Zeilberger's fast creative telescoping from hypergeometric terms to arbitrary $\partial$-finite functions annihilated by an Ore ideal $I$, finding $P(x, \partial_x) - \partial_y Q(x, y, \partial_x, \partial_y) \in I$ via coupled first-order rational systems.

Let $K$ be a field of characteristic $0$, let $\mathbb{A} = K[x, y]\langle \partial_x, \partial_y \rangle$ be a polynomial Ore algebra with rational localization $\mathbb{O} = K(x, y)\langle \partial_x, \partial_y \rangle$ in which $\partial_y$ is an integration or summation skew derivation ($\partial_y = D_y$ for definite integration or $\partial_y = \Delta_y = S_y - 1$ for definite summation, commuting with $x$ and $\partial_x$). Let $I \subset \mathbb{O}$ be a $\partial$-finite left ideal with finite $K(x, y)$-basis $U = (u_1, \dots, u_d)$ of $\mathbb{O}/I$ (computed from a left Gröbner basis $G$ of $I$).

**Chyzak's Algorithm (2000):** For a trial order $r \in \mathbb{N}$, search for undetermined rational functions $\eta_0(x), \dots, \eta_r(x) \in K(x)$ (not all zero) and $q_1(x, y), \dots, q_d(x, y) \in K(x, y)$ such that

$$
P(x, \partial_x) - \partial_y Q \in I, \qquad P = \sum_{j=0}^{r} \eta_j(x)\, \partial_x^j, \qquad Q = \sum_{i=1}^{d} q_i(x, y)\, u_i.
$$

Reducing both $P$ and $\partial_y Q$ modulo $G$ into the $d$-dimensional basis $U$ transforms membership in $I$ into a **coupled first-order linear system** over $K(x, y)$:

$$
\partial_y(\mathbf{q}) + M(x, y)\, \sigma_y(\mathbf{q}) = \sum_{j=0}^{r} \eta_j(x)\, \mathbf{v}_j(x, y),
$$

where $M(x, y) \in K(x, y)^{d \times d}$ is the multiplication matrix of $\partial_y$ on $\mathbb{O}/I$ (using $\partial_y(q_i u_i) = \partial_y(q_i) u_i + \sigma_y(q_i) \partial_y u_i$, which holds for both $\partial_y = D_y$ and $\partial_y = \Delta_y$). Uncoupling via cyclic vectors (or Abramov–Barkatou rational-solution algorithms) decides whether a solution exists at order $r$ and returns the exact certified pair $(P, Q)$. When $\mathbb{A}/(I \cap \mathbb{A})$ is holonomic (minimal Bernstein dimension), Zeilberger's elimination theorem guarantees existence of a telescoper at some finite order $r$, so incrementing $r = 0, 1, 2, \dots$ terminates.

## Expansion

This frontier theorem should be expanded into four verified components following Chyzak (2000), Sections 3–4:

1. Construct the companion multiplication matrices of $\partial_x$ and $\partial_y$ on the finite $K(x, y)$-basis $U$ of $\mathbb{O}/I$ from a left Gröbner basis $G$.
2. Prove the exact equivalence between the creative-telescoping membership $P - \partial_y Q \in I$ and the parameterized coupled first-order rational system over $K(x, y)$.
3. Formalize rational-solution reduction for coupled linear differential/difference systems (Barkatou's universal denominator or cyclic-vector reduction to scalar Abramov/Bronstein rational solvers) with linear parameters $\eta_0(x), \dots, \eta_r(x) \in K(x)$.
4. Establish termination for holonomic modules via Bernstein's inequality and Zeilberger's holonomic elimination theorem (Zeilberger 1990, Theorem 2).

## Depends on

- [Effective closure of partial-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Proof depends on

- [Effective closure of partial-finite ideals in rational Ore algebras](partial-finite-ore-ideal-closure.md)

## Sources

- F. Chyzak, "An extension of Zeilberger's fast algorithm to general holonomic functions," *Discrete Math.* 217 (2000), 115–134 (§3–§4), <https://doi.org/10.1016/S0012-365X(99)00259-9>.
- F. Chyzak and B. Salvy, "Non-commutative elimination in Ore algebras proves multivariate identities," *J. Symbolic Comput.* 26 (1998), 187–227 (§4), <https://doi.org/10.1006/jsco.1998.0207>.
- D. Zeilberger, "A holonomic systems approach to special functions identities," *J. Comput. Appl. Math.* 32 (1990), 321–368 (§2–§3), <https://doi.org/10.1016/0377-0427(90)90042-X>.
