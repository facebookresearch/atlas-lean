# Bounded self-financing under an aggressive real-rate rule

In the setting of [self-financing under a real-rate rule](self-financing-under-a-real-rate-rule.md), with its $c$, $T = \tau_y - \beta\varphi D > 0$, matrix $M$, degree of self-financing $\nu$ and threshold $\bar\varphi$, suppose
$\kappa \ge 0$ and $\bar\varphi < \varphi < \tau_y/(\beta D)$. For $\tau_d \in (0, 1)$ let $\lambda_2 \le \lambda_1$ be the eigenvalues of $M$.

**Theorem 2, part 2.**

1. The eigenvalues are real and nonnegative, $\lambda_1 > 1$, and $\lambda_2$ is continuous and strictly decreasing in $\tau_d$. There is a unique $\bar\tau_d(\varphi) \in (0, 1)$ with
    $\lambda_2 \le 1$ if and only if $\tau_d \ge \bar\tau_d(\varphi)$.

2. If $\tau_d \ge \bar\tau_d(\varphi)$, every bounded equilibrium satisfies $y_t = \chi(d_t + \varepsilon_t)$ and $\mathbb E_t[d_{t+1}] = \lambda_2(d_t + \varepsilon_t)$ with $\chi = (1 - \tau_d - \beta\lambda_2)/T > 0$, and

    $$\nu = \frac{(\tau_y + \kappa D)\chi}{\tau_d + (\tau_y + \kappa D)\chi} \le \bar\nu(\varphi) = \frac{(\tau_y + \kappa D)\bar\chi}{\bar\tau_d(\varphi) + (\tau_y + \kappa D)\bar\chi} < 1,\qquad \bar\chi = \frac{1 - \bar\tau_d(\varphi)}{T} .$$

3. If $\tau_d < \bar\tau_d(\varphi)$ and the shocks $\varepsilon_t$ are nondegenerate, there is no bounded equilibrium. If $\tau_d > \bar\tau_d(\varphi)$ and the shocks are bounded, the path of part 2
    is a bounded equilibrium.

*Proof.*

- *Eigenvalues.* With $a = (1 - \tau_d)/\beta > 0$, $b = cT > 0$ and $q = 1 + \sigma\varphi > 1$, the characteristic polynomial is $\lambda^2 - (a + b + q)\lambda + qa$, whose discriminant is
    $(a + b - q)^2 + 4qb > 0$. So the roots are real, with positive sum and product, and

    $$\lambda_2 = \frac{a + b + q - \sqrt{(a + b - q)^2 + 4qb}}{2} .$$

- *Monotonicity in $\tau_d$.* With $Q = (a + b - q)^2 + 4qb$,

    $$\frac{\partial\lambda_2}{\partial a} = \frac12\Bigl(1 - \frac{a + b - q}{\sqrt Q}\Bigr) > 0,$$

    and $a$ is strictly decreasing in $\tau_d$, so $\lambda_2$ is strictly decreasing in $\tau_d$. As $\tau_d \to 1$, $a \to 0$ and the product $qa$ of the roots tends to $0$ while their
    sum stays positive, so $\lambda_2 \to 0$.

- *Small $\tau_d$.* With $P$ the characteristic polynomial, $P(a) = -acT < 0$, so $\lambda_2 < a < \lambda_1$. At $\tau_d = 0$, $P(1) = \sigma\varphi(1 - \beta)/\beta - cT$, which is positive
    exactly when $\varphi > \bar\varphi$ (the computation of the threshold page). Then $1 < a = 1/\beta$ and $P(1) > 0$ force $1 < \lambda_2$, and by continuity $\lambda_2 > 1$ for small $\tau_d > 0$.
    The intermediate value theorem and strict monotonicity give $\bar\tau_d(\varphi)$.

- *$\lambda_1 > 1$.* $P(1) = (1 - a)(1 - q) - b$. If $a < 1$ this is negative, so $\lambda_2 < 1 < \lambda_1$; if $a \ge 1$, then $\lambda_1 \ge (a + b + q)/2 > 1$.
- *Determinacy.* Write $x_t = (d_t + \varepsilon_t, y_t)$; since $\mathbb E_t[\varepsilon_{t+1}] = 0$, $\mathbb E_t[x_{t+1}] = Mx_t$. Let $w = (w_1, w_2)$ be a left eigenvector of $M$ for $\lambda_1$ and $u_t = w\cdot x_t$, so
    $\mathbb E_t[u_{t+1}] = \lambda_1u_t$ and $u_t = \lambda_1^{-k}\mathbb E_t[u_{t+k}]$ for all $k$. On a bounded path the right side tends to $0$, so $u_t = 0$. Here $w_2 \ne 0$, since otherwise
    $wM = \lambda_1w$ would force the entry $-T/\beta$ of $M$ to vanish. So $y_t = \chi(d_t + \varepsilon_t)$ with $\chi = -w_1/w_2$, and $x_t$ lies on the eigenline of $\lambda_2$, which gives
    $\mathbb E_t[d_{t+1}] = \lambda_2(d_t + \varepsilon_t)$; the first row of $M$ then gives $\chi = (1 - \tau_d - \beta\lambda_2)/T$.

- *Part 2.* $\lambda_2 < a$ gives $1 - \tau_d - \beta\lambda_2 > 0$, so $\chi > 0$. The formula for $\nu$ along such a path is the source's (D.16). Since $\lambda_2 \ge 0$ and $\tau_d \ge \bar\tau_d(\varphi)$,
    $\chi \le (1 - \tau_d)/T \le \bar\chi$, and $\nu$ is increasing in $\chi > 0$ and decreasing in $\tau_d$, so $\nu \le \bar\nu(\varphi)$, which is below $1$ because $\bar\tau_d(\varphi) > 0$.
- *Part 3.* If $\tau_d < \bar\tau_d(\varphi)$, both eigenvalues exceed $1$, and the argument above for each of two independent left eigenvectors gives $x_t = 0$ for all $t$.
    Then $y_t = 0$, so $\pi_t = 0$ by the Phillips curve, there are no inflation surprises, and $d_t = \mathbb E_{t-1}[d_t]$; also $\mathbb E_{t-1}[x_t] = Mx_{t-1} = 0$ gives
    $\mathbb E_{t-1}[d_t] = 0$. So $d_t = 0$ for $t \ge 1$, and $d_0 = -D\pi_0 = 0$; then $x_t = 0$ forces $\varepsilon_t = 0$ for all $t$, which is impossible for nondegenerate shocks. If $\tau_d > \bar\tau_d(\varphi)$, then $\lambda_2 < 1$; with
    $\pi_t = \kappa\chi(d_t + \varepsilon_t)/(1 - \beta\lambda_2)$, the budget gives $d_{t+1} = \lambda_2(d_t + \varepsilon_t) - c\,\varepsilon_{t+1}$ with $c = s/(1 + s) \in [0, 1)$, $s = D\kappa\chi/(1 - \beta\lambda_2)$, which is
    bounded for bounded shocks. $\square$

The source proves part 2 of its Theorem 2 in its Appendix D.5 for equilibria of the form (19); the determinacy step and part 3 are this page's own routine
completion. At $\tau_d = \bar\tau_d(\varphi)$, where $\lambda_2 = 1$, the candidate path has
$d_{t+1} = d_t + \varepsilon_t - c\,\varepsilon_{t+1}$, a unit root, so whether a bounded path exists depends on the notion of boundedness; existence there is not stated.

## Depends on

- [Self-financing under a real-rate rule](self-financing-under-a-real-rate-rule.md)

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 5.1, Theorem 2, part 2 (p.1375), and Supplemental Material, Appendix D.5, equations (D.16)–(D.22), footnote 37 and the proof of part 2 (pp.18–21).
