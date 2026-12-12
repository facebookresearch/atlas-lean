# Tello-Winkler theorem on the parabolic-elliptic chemotaxis system with logistic source

For the parabolic–elliptic chemotaxis system with logistic source, logistic damping $b > (n-2)\chi/n$ gives global bounded solutions, and $b > 2\chi$ makes the constant state globally asymptotically stable.

Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with smooth boundary, $\chi > 0$, $a \ge 0$, $b > 0$, and consider $u_t = \Delta u - \chi\nabla\cdot(u\nabla v) + au - bu^2$, $0 = \Delta v - v + u$ in $\Omega \times (0, \infty)$ with $\partial_\nu u = \partial_\nu v = 0$ and initial data $u_0 \in C^0(\overline{\Omega})$, $u_0 \ge 0$, $u_0 \not\equiv 0$.

**Theorem (Tello–Winkler 2007).** Under the hypotheses above: (i) if $b > (n-2)\chi/n$ the problem has a unique global classical solution, bounded in $L^\infty$ uniformly in time; (ii) if $a > 0$ and $b > 2\chi$ then

$$
\lVert u(t) - \tfrac{a}{b} \rVert_{L^\infty(\Omega)} + \lVert v(t) - \tfrac{a}{b} \rVert_{L^\infty(\Omega)} \to 0 \qquad (t \to \infty) .
$$

Substituting $\Delta v = v - u$ turns the cross term into $\chi u(u - v)$, which the logistic term dominates in $L^p$ estimates; a Lyapunov functional gives the stability statement.

## Depends on

None.

## Proof depends on

- [Gagliardo–Nirenberg interpolation inequality](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Elliptic substitution and local existence
2. L^p bounds under b > (n-2) chi / n and Moser iteration to uniform bounds
3. Lyapunov functional and convergence to the constant steady state when b > 2 chi

## Sources

- [J. I. Tello and M. Winkler, *A Chemotaxis System with Logistic Source*, Comm. Partial Differential Equations 32 (2007), 849-877](https://doi.org/10.1080/03605300701319003)
