# A sunspot solution with one-period zero lower bound episodes

Consider the model, as in the source's Subsection 2.6,

$$r + \mathbb E_t\pi_{t+1} = i_t = \max\{0,\ r + \phi\pi_t - \psi\pi_{t-1}\},$$

with $\phi = 2$, $\psi \in (0, 1)$ and $r > 0$, and let $\delta \in (0, 1)$. Put

$$A_\delta = \frac{1 - \sqrt{1 - (1 - \delta)\psi}}{1 - \delta},\qquad K_\delta = 2\delta + (1 - \delta)[1 - (1 - \delta)A_\delta]A_\delta,$$

$$B_\delta = -\frac{r\delta}{K_\delta},\qquad C_\delta = -\frac{r[2 - (1 - \delta)(1 + A_\delta)]}{K_\delta} .$$

Then:

1. $A_\delta \in (0, 1)$, $B_\delta < 0$ and $C_\delta < 0$.
2. *A rational expectations solution.* Let $\bar\pi_\delta = B_\delta/(1 - A_\delta)$, and let $\pi_0 \in [C_\delta, \bar\pi_\delta)$. Suppose that each period, independently and with probability
    $1 - \delta$, $\pi_t = A_\delta\pi_{t-1} + B_\delta$, and otherwise $\pi_t = C_\delta$. Then $\pi_t \in [C_\delta, \bar\pi_\delta)$ for all $t$, and the model's equation holds every period, with
    $i_t = r + \phi\pi_t - \psi\pi_{t-1} > 0$ in the first case and $i_t = 0$ in the second.

3. *Limits.* As $\delta \to 0$, $A_\delta \to A = 1 - \sqrt{1 - \psi}$, $B_\delta \to 0$ and $C_\delta \to -A^{-1}r$.

*Proof.*

- *Coefficients.* $A_\delta$ is the smaller root of $(1 - \delta)A^2 = 2A - \psi$, so it is positive, and $1 - (1 - \delta)\psi > \delta$ gives $A_\delta < 1/(1 + \sqrt\delta) < 1$. Then $(1 - \delta)A_\delta < 1$,
    so $K_\delta > 0$, and $(1 - \delta)(1 + A_\delta) < 2$, so $B_\delta < 0$ and $C_\delta < 0$.

- *Euler equation.* Given $\pi_t$, the next period's inflation has expectation

    $$\mathbb E_t\pi_{t+1} = (1 - \delta)(A_\delta\pi_t + B_\delta) + \delta C_\delta .$$

    In the first case, matching the coefficient of $\pi_{t-1}$ and the constant in $r + \mathbb E_t\pi_{t+1} = r + 2\pi_t - \psi\pi_{t-1}$ gives $(1 - \delta)A_\delta^2 = 2A_\delta - \psi$ and

    $$(1 - \delta)(1 + A_\delta)B_\delta + \delta C_\delta = 2B_\delta .$$

    In the second case $r + \mathbb E_t\pi_{t+1} = 0$ reads $r + (1 - \delta)(A_\delta C_\delta + B_\delta) + \delta C_\delta = 0$. The stated $B_\delta, C_\delta$ solve these two linear equations, by direct
    substitution.

- *The interval.* The first transition moves $\pi$ to $A_\delta\pi + B_\delta$, and $A_\delta\pi + B_\delta - \bar\pi_\delta$ equals $A_\delta(\pi - \bar\pi_\delta)$. Expanding with $(1 - \delta)A_\delta^2 = 2A_\delta - \psi$,

    $$\bar\pi_\delta - C_\delta = \frac{(1 - \psi)r}{(1 - A_\delta)K_\delta} > 0 .$$

    So both transitions keep $\pi_t$ in $[C_\delta, \bar\pi_\delta)$.

- *The rule.* In the first case the rule's argument is

    $$r + 2\pi_t - \psi\pi_{t-1} = r + 2B_\delta + (1 - \delta)A_\delta^2\pi_{t-1},$$

    which is at least its value at $\pi_{t-1} = C_\delta$, and the same expansion gives

    $$r + 2B_\delta + (1 - \delta)A_\delta^2C_\delta = \frac{(1 - \delta)A_\delta(1 - \psi)r}{K_\delta} > 0 .$$

    In the second case $r + 2C_\delta - \psi\pi_{t-1} \le r + (2 - \psi)C_\delta$, and

    $$r + (2 - \psi)C_\delta = -\frac{\psi(1 - \psi)r}{A_\delta K_\delta} < 0,$$

    so the maximum is $0$.

- *Limits.* As $\delta \to 0$, $A_\delta \to 1 - \sqrt{1 - \psi}$, $K_\delta \to (1 - A)A > 0$, so $B_\delta \to 0$ and $C_\delta \to -r(1 - A)/((1 - A)A) = -A^{-1}r$. $\square$

The source states this in its Subsection 2.6 and proves it in its online Appendix H.2. Its discussion of deflationary bias and of the comparison
with earlier sunspot equilibria is not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Subsection 2.2 (manuscript p.5) and Subsection 2.6 (manuscript pp.11–12), and from the author-hosted online appendix accompanying it, Appendix H.2 (appendix pp.61–62).
