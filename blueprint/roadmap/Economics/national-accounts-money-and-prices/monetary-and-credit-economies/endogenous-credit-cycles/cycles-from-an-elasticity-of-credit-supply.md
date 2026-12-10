# Cycles from an elasticity of credit supply

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), let $V(\phi) = U^1[h(\phi), \phi]$ and
$\eta(\phi) = \phi V'(\phi)/V(\phi)$ be as in [cycles from an elasticity condition](cycles-from-an-elasticity-condition.md). Assume
$x^* > 0$, $y^* > 0$, $U^1(x^*, y^*) > 0$ and $U^1_x(x^*, y^*) > 0$, and that $h$ and $V$ are differentiable at $y^*$ from the left, and write
$h'(y^*)$, $V'(y^*)$ for these one-sided derivatives. Let

$$e = \frac{y^*\,h'(y^*)}{h(y^*)} = \frac{y^*\,h'(y^*)}{x^*}$$

be the elasticity of credit supply at the unconstrained point. Then

$$\eta(y^*) < -1 \iff e < 1 - \frac{U^1(x^*, y^*)}{U^1_x(x^*, y^*)\,x^*} .$$

So the condition of the elasticity corollary holds exactly when credit supply is inelastic enough at $y^*$.

*Proof.* Write $U^1, U^1_x, U^1_y$ for the values at $(x^*, y^*)$. Since $h(\phi) = x^*$ at $\phi = y^*$, the chain rule gives
$V'(y^*) = U^1_x h'(y^*) + U^1_y$. The unconstrained contract satisfies $U^1_x x^* + U^1_y y^* = 0$, so $U^1_y = -U^1_x x^*/y^*$ and

$$\eta(y^*) = \frac{y^*\bigl(U^1_x h'(y^*) + U^1_y\bigr)}{U^1} = \frac{U^1_x}{U^1}\bigl(y^* h'(y^*) - x^*\bigr) = \frac{U^1_x x^*}{U^1}\,(e - 1).$$

As $U^1_x x^*/U^1 > 0$, $\eta(y^*) < -1$ if and only if $e - 1 < -U^1/(U^1_x x^*)$, which is the claim. $\square$

The source derives the equivalence in its Appendix C by a different route, through the derivative of $V$ near $y^*$; this page
states the hypotheses the computation uses ($U^1(x^*, y^*) > 0$, $U^1_x(x^*, y^*) > 0$, positive $x^*, y^*$, one-sided
differentiability at $y^*$). The proof is this page's own.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)
- [Cycles from an elasticity condition](cycles-from-an-elasticity-condition.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Appendix C (alternative elasticity conditions), printed pp.963–964, and the elasticity defined before Corollary 1, printed p.955.
