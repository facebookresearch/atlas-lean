# Exponential collapse and antipodal instability for two-token self-attention

Under identity-value continuous-time self-attention at any $\beta \ge 0$, every non-antipodal pair of unit tokens collapses exponentially to their initial unit midpoint, while antipodal pairs form an unstable equilibrium.

Let $d \ge 2$ and $\beta \ge 0$, and let $(x_1(t), x_2(t)) \in (\mathbb{S}^{d-1})^2$ solve the identity-value continuous-time self-attention ODE with $u(t) = \langle x_1(t), x_2(t) \rangle$ and $u_0 = u(0)$.

1. **Two-sided exponential collapse.** If $-1 < u_0 < 1$, then $u(t)$ is strictly increasing on $[0, \infty)$ and satisfies, for every $t \ge 0$,

$$
(1 - u_0) e^{-2t} \le 1 - u(t) \le (1 - u_0) \exp\!\left(-\frac{2(1 + u_0)}{1 + e^{\beta(1 - u_0)}}\, t\right).
$$

Consequently $\lim_{t \to +\infty} u(t) = 1$, and both tokens converge exponentially to the conserved unit midpoint $m_0 = (x_1(0) + x_2(0)) / \|x_1(0) + x_2(0)\|_2$ via $\|x_i(t) - m_0\|_2^2 = 2 - \sqrt{2(1 + u(t))} \le 1 - u(t)$.

2. **Instability of antipodal fixed points.** Every antipodal pair $(x_1, -x_1)$ ($u = -1$) is a fixed point of the flow, and it is dynamically unstable: linearizing the inner-product ODE around $u = -1$ (setting $u = -1 + \varepsilon$) gives $\dot{\varepsilon} = \lambda_{-1} \varepsilon + O(\varepsilon^2)$ with strictly positive growth rate

$$
\lambda_{-1} = \frac{4}{1 + e^{2\beta}} > 0,
$$

and every trajectory starting in $(-1, 1)$ escapes the neighborhood of $u = -1$ to $u = 1$.

**Proof.** For $u_0 \in (-1, 1)$, the exact ODE $\dot{u} = 2 a(u)(1 - u^2)$ with $a(u) = (1 + e^{\beta(1 - u)})^{-1}$ satisfies $\dot{u} > 0$ on $(-1, 1)$, so $u(t) \in [u_0, 1)$ for all $t \ge 0$. Because $\beta \ge 0$ and $0 \le 1 - u(t) \le 1 - u_0$, monotonicity gives $a(u_0) \le a(u(t)) \le \frac{1}{2}$ and $1 + u_0 \le 1 + u(t) \le 2$. Writing $w(t) = 1 - u(t) > 0$, we obtain $-2 w(t) \le \dot{w}(t) = -2 a(u(t))(1 + u(t)) w(t) \le -2 a(u_0)(1 + u_0) w(t)$. Applying the differential comparison inequality yields the two-sided exponential bound. At $u = -1$, $1 - u^2 = 0$ gives a fixed point, and substituting $u = -1 + \varepsilon$ yields $2(1 + e^{\beta(2 - \varepsilon)})^{-1} \varepsilon (2 - \varepsilon) = \frac{4}{1 + e^{2\beta}} \varepsilon + O(\varepsilon^2)$.

## Depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [One-sided decay estimate for a linear differential inequality](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/le-of-decay.md)

## Proof depends on

- [Exact inner-product ODE for two-token spherical self-attention](two-token-inner-product-ode.md)
- [One-sided decay estimate for a linear differential inequality](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/le-of-decay.md)
- [Exponential decay to zero](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/differential-inequalities-and-comparison/tendsto-zero-of-decay.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 4 (clustering rate and saddle instability). <https://doi.org/10.1090/bull/1863>
