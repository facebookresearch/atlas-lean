# Credit cycles with power utilities

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), let

$$U^1(x, y) = \frac{x^{1-a}}{1 - a} - y,\qquad U^2(y, x) = y - \frac{x^{1+\gamma}}{1 + \gamma},\qquad 0 \le a < 1,\ \gamma > 0,\ (1 - a)\gamma > (1 + \gamma)a,\ 0 < \lambda \le 1,$$

which satisfy the model's assumptions away from $x = 0$, where they need not be twice differentiable (nothing below uses
derivatives there); $\lambda \le 1$ is the model's bound on the gain from diversion. Write $\kappa = \beta\pi/\lambda$ and $b = (1 - a)/(1 + \gamma)$.

1. $(x^*, y^*) = (1, 1)$ and $h(\phi) = \phi^{1/(1+\gamma)}$, so $f(\phi) = \kappa\bigl(\phi^b/(1 - a) - \phi\bigr) + \beta\phi$ for $0 \le \phi < 1$ and
   $f(\phi) = \kappa a/(1 - a) + \beta\phi$ for $\phi \ge 1$.

2. There is exactly one positive steady state $\phi_s$. The repayment constraint binds there ($\phi_s < 1$) if and only if
   $a = 0$ or $\pi/\lambda < (1 - a)(1 - \beta)/(a\beta)$, and then

    $$\phi_s^{(a+\gamma)/(1+\gamma)} = \Bigl[(1 - a)\Bigl(1 + \frac{1 - \beta}{\beta}\,\frac{\lambda}{\pi}\Bigr)\Bigr]^{-1}.$$

3. If $\phi_s < 1$, then $f'(\phi_s) < -1$ if and only if

    $$\frac{\pi}{\lambda} > 1 + \frac{2 + \gamma - a}{\beta(a + \gamma)} .$$

4. If $\phi_s < 1$ and $f'(\phi_s) < -1$, there is a two-period cycle: an equilibrium alternating between debt limits
   $\phi_1 < \phi_s < \phi_2$. Both conditions hold when $a = 0$ and $\pi/\lambda > 1 + (2 + \gamma)/(\beta\gamma)$, and when $a > 0$ and

    $$1 + \frac{2 + \gamma - a}{\beta(a + \gamma)} < \frac{\pi}{\lambda} < \frac{1 - a}{a}\,\frac{1 - \beta}{\beta};$$

    for $a > 0$ both conditions require $\beta < [\gamma(1 - a) - a(1 + \gamma)]/(a + \gamma)$, which is positive because $(1 - a)\gamma > (1 + \gamma)a$.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>:
    - Section III: functional forms (15) and Examples 1–2;
    - Section IV: Corollaries 2 and 3;
    - Appendix A: proofs of Propositions 1 and 3 and of Corollary 2.
