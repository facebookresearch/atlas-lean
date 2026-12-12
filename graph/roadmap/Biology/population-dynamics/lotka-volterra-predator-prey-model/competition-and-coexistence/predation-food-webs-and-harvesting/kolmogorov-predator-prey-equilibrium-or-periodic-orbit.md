# Kolmogorov's theorem on predator-prey systems: stable equilibrium or periodic orbit

A planar predator–prey system with weakly self-limited prey and a predator that can invade the prey-only state has a unique interior equilibrium, and every interior orbit tends either to it or to a periodic orbit around it.

Let $x' = xf(x, y)$, $y' = yg(x, y)$ on $\mathbb{R}^2_+$ with $f, g$ continuously differentiable on $\mathbb{R}^2_+$, and assume: $f_x \le 0$, $f_y < 0$, $g_x > 0$ and $g_y \le 0$ on $\mathbb{R}^2_+$; $f(0, 0) > 0$ and $g(0, 0) < 0$; there are $A, B > 0$ with $f(0, A) = 0$, $f(B, 0) = 0$, $f_x(B, 0) < 0$ and $f(x, 0) < 0$ for $x > B$; the predator can invade the prey-only equilibrium, $g(B, 0) > 0$; and there is $Y > 0$ with $g(x, y) < 0$ for $0 \le x \le 2B$ and $y \ge Y$.

**Theorem (Kolmogorov, 1936; Albrecht, Gatzke, Haddad and Wax, 1974).** There is exactly one equilibrium $(x^*, y^*) \in (0,\infty)^2$, all solutions starting in $(0,\infty)^2$ are bounded, and the omega-limit set of each such solution is either $\{(x^*, y^*)\}$ or a periodic orbit surrounding it:

$$
\omega\bigl(x(0), y(0)\bigr) \in \bigl\{\{(x^*, y^*)\},\ \gamma \ \text{a periodic orbit around } (x^*, y^*)\bigr\}.
$$

Uniqueness: the prey isocline is the graph of a nonincreasing function $\varphi$ on $[0, B]$ with $\varphi(0) = A$, $\varphi(B) = 0$, and $G(x) = g(x, \varphi(x))$ has $G' = g_x + g_y\varphi' > 0$ with $G(0) < 0 < G(B)$. At the equilibrium the Jacobian has determinant $x^*y^*(f_xg_y - f_yg_x) > 0$, so it is not a saddle, while $(0, 0)$ and $(B, 0)$ are hyperbolic saddles whose stable manifolds lie in the axes. With the Dulac multiplier $1/(xy)$ the divergence is $f_x/y + g_y/x \le 0$; if $f_x < 0$ or $g_y < 0$ throughout the open quadrant, the Bendixson–Dulac criterion excludes periodic orbits and every interior orbit converges to $(x^*, y^*)$. Without such strictness periodic orbits can occur: for $f(x, y) = F(x) - y$ with $F$ smooth, nonincreasing, $F = 1$ on $[0, 1]$ and $F(2) = 0 > F'(2)$, and $g(x, y) = x - 1/2 - H(y)$ with $H$ smooth, nondecreasing, $H = 0$ on $[0, 2]$ and $H \ge 5$ on $[3, \infty)$ (so $Y = 3$), all hypotheses hold and the orbits near $(1/2, 1)$ form a Lotka–Volterra centre, so periodic orbits need not be isolated.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The sign conditions, the prey isocline as a nonincreasing graph and uniqueness of the interior equilibrium via the increasing function G.
2. Boundedness of solutions and the hyperbolic saddle structure of the boundary equilibria, excluding boundary omega-limit sets.
3. The Poincaré–Bendixson alternative, the Dulac criterion excluding periodic orbits under strict self-limitation, and the centre example.

## Sources

- [K.-H. Albrecht, H. Gatzke, A. Haddad and N. Wax, *The dynamics of two interacting populations*, J. Math. Anal. Appl. 46 (1974), 658-670](https://doi.org/10.1016/0022-247x%2874%2990267-4)
