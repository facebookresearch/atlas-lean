# Self-financing under delayed fiscal adjustment

In the [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md), suppose $\omega \in (0, 1)$, $\tau_y > 0$ and $\kappa \ge 0$, write $D = D_{ss}/Y_{ss}$, and let fiscal policy follow the
delayed-adjustment rule with delay $H \ge 1$ and a date-0 shock $\varepsilon_0 \ne 0$. As in the source, aggregate demand takes the recursive form

$$y_t = A(d_t - t_t) + \mathbb E_t[y_{t+1}],\qquad A = \frac{(1 - \beta\omega)(1 - \omega)}{\beta\omega},$$

and among the equilibria consider the one selected by the source, with $y_t = 0$ for $t \ge H$. Let $\chi_0 = 0$ and $\chi_k = g(\chi_{k-1})$ for $k \ge 1$, where

$$g(\chi) = \frac{A + \chi/\beta}{1 + (A + \chi/\beta)\tau_y} .$$

1. *Characterization.* For $t \le H - 1$, $y_t = \chi_{H-t}(d_t + \varepsilon_t)$, and $\chi_k \in (0, 1/\tau_y)$ is strictly increasing in $k \ge 1$.
2. *Self-financing.* With $\nu' = 1 - \prod_{k=1}^H(1 - \tau_y\chi_k)$, the degree of self-financing and its components are

    $$\nu = \frac{(1 + \lambda)\nu'}{1 + \lambda\nu'},\qquad \nu_p = \frac{\lambda}{1 + \lambda}\nu,\qquad \nu_y = \frac{1}{1 + \lambda}\nu,\qquad \lambda = \frac{\kappa D}{\tau_y} .$$

3. *Theorem 1, delayed-adjustment rule.* $\nu \in (0, 1)$ is strictly increasing in $H$, and $\nu \to 1$ as $H \to \infty$.
4. *Proposition 3, delayed-adjustment rule.* For each $H$, $\nu$ is strictly decreasing in $\omega$.

The source characterizes this equilibrium in its Supplemental Material, Appendix A.3, deriving the recursive demand relation from its aggregate demand relation with a zero real rate, and selects the equilibrium with $y_t = 0$ for $t \ge H$; it uses the characterization in its proofs of Theorem 1, Proposition 2 and Proposition 3 for this rule (Appendices D.2–D.4). The source's statement that the limits $\tau_d \to 0$ and $H \to \infty$ give the same path is not stated here.

## Depends on

- [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md)
- [Self-financing rises to one as fiscal adjustment is delayed](degree-of-self-financing-and-fiscal-delay.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 4, Theorem 1, Proposition 2 and Proposition 3 (pp.1367–1368, 1374), and Supplemental Material, Appendix A.3, equations (A.3)–(A.12) (pp.3–5), and Appendices D.2–D.4 (pp.15–18).
