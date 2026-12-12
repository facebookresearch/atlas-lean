# Winkler's boundedness theorem for the fully parabolic chemotaxis system with strong logistic damping

Strong logistic damping prevents chemotactic collapse in every dimension: if $\mu$ is large compared with $\chi$, the fully parabolic Keller–Segel system with logistic source has global uniformly bounded classical solutions.

Let $\Omega \subset \mathbb{R}^n$, $n \ge 1$, be a bounded convex domain with smooth boundary, $\chi > 0$, $r \in \mathbb{R}$, $\mu > 0$, and consider $u_t = \Delta u - \chi\nabla\cdot(u\nabla v) + ru - \mu u^2$, $v_t = \Delta v - v + u$ with Neumann data and initial data $u_0 \in C^0(\overline{\Omega})$, $u_0 \ge 0$, $v_0 \in W^{1,\infty}(\Omega)$, $v_0 \ge 0$.

**Theorem (Winkler 2010).** Under the hypotheses above there is $\mu_0 = \mu_0(n, \chi, \Omega) > 0$ such that if $\mu > \mu_0$ the problem has a unique global classical solution and

$$
\sup_{t > 0} \left( \lVert u(t) \rVert_{L^\infty(\Omega)} + \lVert v(t) \rVert_{W^{1,\infty}(\Omega)} \right) < \infty .
$$

The proof couples an $L^p$ estimate for $u$ with maximal Sobolev regularity for the $v$ equation; large $\mu$ absorbs the cross term, and convexity is used in the boundary integral of the gradient estimate.

## Depends on

None.

## Proof depends on

- [Gagliardo–Nirenberg interpolation inequality](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local existence and extensibility criterion for the chemotaxis–growth system
2. Coupled differential inequality for integral norms of u and the gradient of v
3. Absorption by logistic damping and passage from integral to uniform bounds

## Sources

- [M. Winkler, *Boundedness in the Higher-Dimensional Parabolic-Parabolic Chemotaxis System with Logistic Source*, Comm. Partial Differential Equations 35 (2010), 1516-1537](https://doi.org/10.1080/03605300903473426)
