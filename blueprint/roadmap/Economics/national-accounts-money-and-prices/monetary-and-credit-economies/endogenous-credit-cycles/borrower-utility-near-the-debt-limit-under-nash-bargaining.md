# Borrower utility near the debt limit under Nash bargaining

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), replace price taking by generalized Nash bargaining:
each period a type 1 agent meets a type 2 agent, and with type 1's bargaining power $\omega \in (0, 1)$ and threat points given by continuation
values, the contract solves

$$\max_{(x_t, y_t)}\ U^1(x_t, y_t)^\omega\,U^2(y_t, x_t)^{1 - \omega}\qquad\text{subject to } y_t \le \phi_t .$$

Write $U^2_x$ and $U^2_y$ for the derivatives of $U^2(y, x)$ in its second and first arguments, and

$$H(x, y) = \omega\,U^1_x(x, y)\,U^2(y, x) + (1 - \omega)\,U^1(x, y)\,U^2_x(y, x).$$

The unconstrained contract $(x^*, y^*)$ satisfies $H(x^*, y^*) = 0$ and $\omega U^1_yU^2 + (1 - \omega)U^1U^2_y = 0$; when $\phi < y^*$ the contract is
$(h(\phi), \phi)$ with $H(h(\phi), \phi) = 0$, and the debt limits follow the recursion of the baseline model with this $h$. Let
$V(\phi) = U^1[h(\phi), \phi]$.

Assume $U^1$ and $U^2$ are twice continuously differentiable near the unconstrained contract, $U^1(x^*, y^*) > 0$, $U^2(y^*, x^*) > 0$, and, with all
terms evaluated there,

$$H_x = \omega\bigl(U^1_{xx}U^2 + U^1_xU^2_x\bigr) + (1 - \omega)\bigl(U^1_xU^2_x + U^1U^2_{xx}\bigr) < 0,$$

$$N = \omega\,U^2\bigl(U^1_yU^1_{xx} - U^1_xU^1_{xy}\bigr) + (1 - \omega)\,U^1\bigl(U^1_yU^2_{xx} - U^1_xU^2_{xy}\bigr) > 0 .$$

Then $h$ is continuously differentiable near $y^*$, with $h$ taken to be the solution of $H(x, \phi) = 0$ through $(x^*, y^*)$,

$$V'(y^*) = \frac{N}{H_x} < 0,$$

and there is $\varepsilon > 0$ with $V'(\phi) < 0$ for $\phi \in (y^* - \varepsilon, y^*]$.

*Proof.* $H$ is continuously differentiable near $(x^*, y^*)$, $H(x^*, y^*) = 0$ and $H_x \ne 0$, so the implicit function theorem gives a
continuously differentiable $h$ with $h(y^*) = x^*$ and $h' = -H_y/H_x$, where

$$H_y = \omega(U^1_{xy}U^2 + U^1_xU^2_y) + (1 - \omega)(U^1_yU^2_x + U^1U^2_{xy}).$$

Then

$$V'(y^*) = U^1_x h' + U^1_y = \frac{U^1_yH_x - U^1_xH_y}{H_x} = \frac{N + \omega\,U^1_x\bigl(U^1_yU^2_x - U^1_xU^2_y\bigr)}{H_x},$$

after expanding and cancelling the terms $(1 - \omega)U^1_xU^1_yU^2_x$. At the unconstrained contract both first-order conditions hold. Since
$U^1, U^2 > 0$ and $\omega \in (0, 1)$, they give $U^1_x/U^2_x = U^1_y/U^2_y = -(1 - \omega)U^1/(\omega U^2)$ when $U^2_x, U^2_y \ne 0$; in every case
$U^1_yU^2_x - U^1_xU^2_y = 0$, because both $(U^1_x, U^2_x)$ and $(U^1_y, U^2_y)$ are orthogonal to $(\omega U^2, (1 - \omega)U^1) \ne 0$. Hence
$V'(y^*) = N/H_x < 0$, and continuity of $V'$ near $y^*$ gives the interval. $\square$

The formula is stated at $y^*$, where the second first-order condition holds and the extra term vanishes. The source asserts the sign for $\phi$ near $y^*$ when $\omega < 1$ and
$y$ is a normal good for both types; this page takes $H_x < 0$ and $N > 0$ directly as hypotheses and does not claim that they are equivalent to
normality. The source's further claims, that $\omega = 1$ or Kalai's proportional solution gives $V' > 0$ and rules out endogenous cycles, and
that cycles then follow "by the same methods", are held and not stated here. The derivation is this page's own.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Appendix B (bargaining), equations (B1)–(B5), printed pp.962–963.
