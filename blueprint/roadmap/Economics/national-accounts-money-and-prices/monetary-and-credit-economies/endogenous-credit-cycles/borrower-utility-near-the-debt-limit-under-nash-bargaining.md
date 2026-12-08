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

Assume $\omega < 1$ and that $y$ is a normal good for both types. Then $V'(\phi) < 0$ for $\phi$ close to $y^*$.

The source's further claims, that $\omega = 1$ or Kalai's proportional solution gives $V' > 0$ and rules out endogenous cycles, and that cycles then follow "by the same methods", are not stated here.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Appendix B (bargaining), equations (B1)–(B5), printed pp.962–963.
