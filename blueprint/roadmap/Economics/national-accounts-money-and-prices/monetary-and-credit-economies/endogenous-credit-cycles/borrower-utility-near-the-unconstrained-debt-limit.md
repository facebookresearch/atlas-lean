# Borrower utility falls near the unconstrained debt limit

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), with Walrasian pricing, let
$G(x, y) = x\,U^2_x(y, x) + y\,U^2_y(y, x)$, so that type 2's condition is $G(x, y) = 0$ and $h(\phi)$ solves $G(h(\phi), \phi) = 0$, and let
$V(\phi) = U^1[h(\phi), \phi]$. Here $U^2_x$ and $U^2_y$ are the derivatives of $U^2(y, x)$ in its second and first arguments. Assume
$x^*, y^* > 0$, that $U^2$ is twice continuously differentiable and $U^1$ continuously differentiable near the unconstrained contract,
that $U^1_x(x^*, y^*) > 0$, and that at $(y^*, x^*)$

$$G_x = U^2_x + x^*U^2_{xx} + y^*U^2_{xy} < 0,\qquad Q = (x^*)^2U^2_{xx} + 2x^*y^*U^2_{xy} + (y^*)^2U^2_{yy} < 0 .$$

Then $h$ is continuously differentiable near $y^*$, with $h$ taken to be the solution of type 2's condition through $(x^*, y^*)$, and

$$V'(y^*) = -\frac{U^1_x(x^*, y^*)\,Q}{y^*\,G_x} < 0 ,$$

so there is $\varepsilon > 0$ with $V'(\phi) < 0$ for $\phi \in (y^* - \varepsilon, y^*]$: near the unconstrained point a tighter debt limit raises the
borrower's period utility.

*Proof.* $G$ is continuously differentiable near $(x^*, y^*)$ and $G(x^*, y^*) = 0$. As $G_x \ne 0$ there, the implicit function theorem
gives a continuously differentiable $h$ near $y^*$ with $h(y^*) = x^*$ and $h' = -G_y/G_x$, where
$G_y = x^*U^2_{xy} + U^2_y + y^*U^2_{yy}$. By the chain rule $V'(y^*) = U^1_x h'(y^*) + U^1_y$, and type 1's condition
$U^1_x x^* + U^1_y y^* = 0$ gives $U^1_y = -U^1_x x^*/y^*$, so

$$V'(y^*) = -\frac{U^1_x}{y^* G_x}\bigl(y^*G_y + x^*G_x\bigr).$$

Now

$$y^*G_y + x^*G_x = (x^*U^2_x + y^*U^2_y) + (x^*)^2U^2_{xx} + 2x^*y^*U^2_{xy} + (y^*)^2U^2_{yy} = G(x^*, y^*) + Q = Q .$$

Hence
$V'(y^*) = -U^1_xQ/(y^*G_x)$, which is negative because $U^1_x > 0$, $Q < 0$ and $y^*G_x < 0$. $V'$ is continuous near $y^*$, so it stays
negative on some $(y^* - \varepsilon, y^*]$. $\square$

The source (Proposition 6) states the sign condition as normality of $y$ for type 2 and proves the proposition by a one-line
calculation at $\phi \to y^*$ from the left; this page takes the two sign conditions that calculation needs directly as hypotheses
($Q < 0$ says that the second derivative of $U^2$ along the ray through $(y^*, x^*)$ is negative; it holds, for example, when
the Hessian of $U^2$ is negative definite there; $G_x < 0$ is the role the source assigns to normality) and does not claim that they are equivalent to normality. The derivation is this page's own.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section IV: Proposition 6, printed p.954; Appendix A: proof of Proposition 6, printed p.961.
