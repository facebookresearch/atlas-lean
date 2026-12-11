
# The stationary log-wealth density is double exponential

For [log wealth with idiosyncratic returns and random lifetimes](log-wealth-with-idiosyncratic-returns-and-random-lifetimes.md), the quadratic $\Gamma$ has one positive root $\varphi_1$ and one negative root $\varphi_2$, and the unique stationary density of log wealth is

$$f(x) = \begin{cases} \bar c\, e^{\varphi_1 (x - x_0)}, & x \le x_0, \\ \bar c\, e^{\varphi_2 (x - x_0)}, & x \ge x_0, \end{cases} \qquad \bar c = \frac{\varphi_1 \varphi_2}{\varphi_2 - \varphi_1} > 0.$$

## Depends on

- [Log wealth with idiosyncratic returns and random lifetimes](log-wealth-with-idiosyncratic-returns-and-random-lifetimes.md)

## Proof depends on

The proof solves linear ordinary differential equations with constant coefficients; it cites no outside theorem.

*Roots.* The product of the roots of $\Gamma$ is $-2\delta/b_0^2 < 0$, so they are real, with $\varphi_1 > 0 > \varphi_2$.

*The formula is a stationary density.* On each side of $x_0$, $f$ is a multiple of $e^{\varphi x}$ with $\Gamma(\varphi) = 0$, so it solves the equation there; it is continuous with value $\bar c$ at $x_0$; and

$$\int_{\mathbb R} f = \bar c \Bigl( \frac{1}{\varphi_1} - \frac{1}{\varphi_2} \Bigr) = \bar c\, \frac{\varphi_2 - \varphi_1}{\varphi_1 \varphi_2} = 1.$$

The jump condition holds because

$$f'(x_0^+) - f'(x_0^-) = \bar c\, (\varphi_2 - \varphi_1) = \varphi_1 \varphi_2 \quad \text{and} \quad \tfrac12 b_0^2\, \varphi_1 \varphi_2 = -\delta.$$

*Uniqueness.* On $(-\infty, x_0)$ every solution is $A e^{\varphi_1 x} + B e^{\varphi_2 x}$; it is integrable near $-\infty$ only if $B = 0$. On $(x_0, \infty)$ every solution is $A' e^{\varphi_1 x} + B' e^{\varphi_2 x}$, integrable near $\infty$ only if $A' = 0$. Continuity makes the two one-sided values at $x_0$ equal, say to $K$, and total mass $1$ forces $K = \bar c$ by the computation above.

## Sources
- K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality", *Journal of Monetary Economics* 94:60–78, 2018, <https://doi.org/10.1016/j.jmoneco.2017.11.008> (version read: the typeset journal article): Section 4.1, Proposition 4.2 with (4.16) and (4.18), and its sketched proof by Laplace transforms. The source sketches the proof; this page proves it directly from the forward equation and states $\bar c$ explicitly, where the source leaves the constants of integration to continuity and the adding-up constraint.
