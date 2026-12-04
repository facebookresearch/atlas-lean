# Credit cycles with power utilities

In the [credit economy with limited commitment](credit-economy-with-limited-commitment.md), let

$$U^1(x, y) = \frac{x^{1-a}}{1 - a} - y,\qquad U^2(y, x) = y - \frac{x^{1+\gamma}}{1 + \gamma},\qquad 0 \le a < 1,\ \gamma > 0,\ 0 < \lambda \le 1,$$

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

    for $a > 0$ this interval is nonempty if and only if $\beta < [\gamma(1 - a) - a(1 + \gamma)]/(a + \gamma)$, which requires
   $(1 - a)\gamma > (1 + \gamma)a$.

*Proof.* Part 1: the condition $U^1_xx + U^1_yy = 0$ reads $x^{1-a} = y$ and type 2's condition $U^2_xx + U^2_yy = 0$ reads
$x^{1+\gamma} = y$; so $x^* = y^* = 1$ and $h(\phi) = \phi^{1/(1+\gamma)}$, and $U^1[h(\phi), \phi] = \phi^b/(1 - a) - \phi$. The two
branches agree at $\phi = 1$, so $f$ is continuous.

Part 2: on $[1, \infty)$, $f(\phi) - \phi = \kappa a/(1 - a) - (1 - \beta)\phi$ is strictly decreasing with root
$\phi_u = \kappa a/((1 - a)(1 - \beta))$. On $(0, 1)$, $f(\phi) = \phi$ if and only if $\phi^{1-b} = R := \kappa/((1 - a)(\kappa + 1 - \beta))$,
and $1 - b = (a + \gamma)/(1 + \gamma) > 0$. Now $R < 1 \iff a\kappa < (1 - a)(1 - \beta) \iff \phi_u < 1$. So if $R < 1$ the only
positive steady state is $R^{1/(1-b)} < 1$, and if $R \ge 1$ it is $\phi_u \ge 1$. The condition $a\kappa < (1 - a)(1 - \beta)$ is the
stated one, and $R^{-1}$ is the bracket in the display.

Part 3: for $0 < \phi < 1$, $f'(\phi) = \kappa\bigl(\phi^{b-1}/(1 + \gamma) - 1\bigr) + \beta$, and $\phi_s^{b-1} = 1/R$, so

$$f'(\phi_s) = (1 - a)(\kappa + 1 - \beta)/(1 + \gamma) - \kappa + \beta .$$

Hence $f'(\phi_s) < -1$ if and only if

$$\kappa(a + \gamma) > (1 - a)(1 - \beta) + (1 + \gamma)(1 + \beta) = (2 + \gamma - a) + \beta(a + \gamma),$$

which is the display.

Part 4: let $g(\phi) = f(f(\phi)) - \phi$. As $b < 1$, there are $c, \phi_0 > 0$ with $f(\phi) \ge c\phi^b$ on $(0, \phi_0]$; by continuity and
$f(0) = 0$, for small $\phi > 0$ also $f(\phi) \le \phi_0$, so $f(f(\phi)) \ge c^{1+b}\phi^{b^2} > \phi$ and $g(\phi) > 0$; and $f(\phi) > \phi$ on
$(0, \phi_s)$, since $f - \mathrm{id}$ is positive near $0$ and has no zero there. At $\phi_s$, $g(\phi_s) = 0$ and
$g'(\phi_s) = f'(\phi_s)^2 - 1 > 0$ by the [chain rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md),
so $g < 0$ just below $\phi_s$. By the [intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
there is $\phi_1 \in (0, \phi_s)$ with $g(\phi_1) = 0$. Put $\phi_2 = f(\phi_1)$; then $f(\phi_2) = \phi_1$ and $\phi_2 > \phi_1$. If $\phi_2 \le \phi_s$,
then $\phi_2 = \phi_s$ would give $\phi_1 = \phi_s$, and $\phi_2 < \phi_s$ would give $\phi_1 = f(\phi_2) > \phi_2$; so $\phi_2 > \phi_s$. The
alternating sequence is nonnegative, bounded and solves $\phi_{t-1} = f(\phi_t)$, so it is an equilibrium. The parameter conditions
combine parts 2 and 3. For $a > 0$, multiplying both ends of the interval by $a\beta(a + \gamma) > 0$ shows that it is nonempty if
and only if

$$a\beta(a + \gamma) + a(2 + \gamma - a) < (1 - a)(1 - \beta)(a + \gamma) ,$$

that is,

$$\beta(a + \gamma) < (1 - a)(a + \gamma) - a(2 + \gamma - a) = \gamma(1 - a) - a(1 + \gamma). \qquad\square$$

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
