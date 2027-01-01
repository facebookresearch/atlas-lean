# Collocation polynomial reconstruction and stage correspondence

Let $s\ge 1$ and $d\ge 0$ be integers, $c_1,\ldots,c_s\in[0,1]$ pairwise distinct, $t_0\in\mathbb R$, $y_0\in\mathbb R^d$ and $h\in\mathbb R\setminus\{0\}$. Set $t_i=t_0+c_i h$. Let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be arbitrary. Write $(A,b,c)$ for the tableau of the [collocation method](collocation-method.md) at these nodes and $\ell_j$ for the $j$-th Lagrange basis polynomial.

Evaluation $u\mapsto (u(t_1),\ldots,u(t_s))$ is a bijection from the [collocation polynomials](polynomial-collocation-at-distinct-runge-kutta-nodes.md) for these data onto the tuples $g\in(\mathbb R^d)^s$ satisfying the stage equations

$$
g_i=y_0+h\sum_{j=1}^s a_{ij}K_j,\qquad K_j=f(t_j,g_j)\quad(1\le i,j\le s).
$$

The inverse assigns to each such tuple the polynomial given, for every $\theta\in\mathbb R$, by

$$
u(t_0+h\theta)=y_0+h\sum_{j=1}^s K_j\int_0^\theta \ell_j(z)\,dz.
$$

For $\theta < 0$ the integral means $-\int_\theta^0\ell_j(z)\,dz$. The step associated with the tuple is

$$
y_0+h\sum_{j=1}^s b_jK_j=u(t_0+h).
$$

The bijection does not require the stage equations to have a solution or to have at most one.

## Depends on

- [Polynomial collocation at distinct Runge–Kutta nodes](polynomial-collocation-at-distinct-runge-kutta-nodes.md)
- [Collocation method with given nodes](collocation-method.md)
- [Stage equations and step of a Runge–Kutta method](../runge-kutta-method.md)
- [Evaluated Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)

## Proof depends on

- [Integral formulas for the collocation coefficients](collocation-methods-and-the-simplifying-conditions.md)
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [The Lagrange interpolant matches the function at the nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant-at-node.md)
- [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md)
- [Evaluating the formal derivative](../../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

The main result is derived here. The following source is credited only for the notion of a collocation polynomial.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the equivalence of collocation methods with implicit Runge–Kutta methods (not read; unverified).
