# Bounded self-financing under an aggressive real-rate rule

In the setting of [self-financing under a real-rate rule](self-financing-under-a-real-rate-rule.md), with its $c$, $T = \tau_y - \beta\varphi D > 0$, matrix $M$, degree of self-financing $\nu$ and threshold $\bar\varphi$, suppose
$\kappa \ge 0$ and $\bar\varphi < \varphi < \tau_y/(\beta D)$. For $\tau_d \in (0, 1)$ let $\lambda_2 \le \lambda_1$ be the eigenvalues of $M$.

**Theorem 2, part 2.**

1. The eigenvalues are real and nonnegative, and $\lambda_2$ decreases with $\tau_d$. There is a unique $\bar\tau_d(\varphi) \in (0, 1)$ with
    $\lambda_2 \le 1$ if and only if $\tau_d \ge \bar\tau_d(\varphi)$.

2. If $\tau_d \ge \bar\tau_d(\varphi)$, any bounded equilibrium of the form $y_t = \chi(d_t + \varepsilon_t)$ and $\mathbb E_t[d_{t+1}] = \lambda_2(d_t + \varepsilon_t)$ has $\chi = (1 - \tau_d - \beta\lambda_2)/T > 0$ and

    $$\nu = \frac{(\tau_y + \kappa D)\chi}{\tau_d + (\tau_y + \kappa D)\chi} \le \bar\nu(\varphi) = \frac{(\tau_y + \kappa D)\bar\chi}{\bar\tau_d(\varphi) + (\tau_y + \kappa D)\bar\chi} < 1,\qquad \bar\chi = \frac{1 - \bar\tau_d(\varphi)}{T} ,$$

    and every bounded equilibrium satisfies $\nu \le \bar\nu(\varphi)$.

The source proves part 2 of its Theorem 2 in its Appendix D.5 for equilibria of the form (19).

## Depends on

- [Self-financing under a real-rate rule](self-financing-under-a-real-rate-rule.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 5.1, Theorem 2, part 2 (p.1375), and Supplemental Material, Appendix D.5, equations (D.16)–(D.22), footnote 37 and the proof of part 2 (pp.18–21).
