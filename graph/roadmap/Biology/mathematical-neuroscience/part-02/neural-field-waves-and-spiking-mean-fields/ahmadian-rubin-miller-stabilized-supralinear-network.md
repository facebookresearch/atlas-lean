# Ahmadian-Rubin-Miller stabilized supralinear network

Excitatory-inhibitory rate networks with supralinear power-law input-output functions respond supralinearly to weak input and approach a linear balanced response at strong input; when the strong-input state is stable, the network becomes inhibition-stabilized as the input grows.

Let $\tau_E \dot r_E = -r_E + k[W_{EE} r_E - W_{EI} r_I + h_E]_+^n$, $\tau_I \dot r_I = -r_I + k[W_{IE} r_E - W_{II} r_I + h_I]_+^n$ with $k > 0$, exponent $n > 1$, weights $W_{EE}, W_{EI}, W_{IE}, W_{II} > 0$, time constants $\tau_E, \tau_I > 0$, and inputs $h = c\, g$ with $g = (g_E, g_I)$, $g_E, g_I > 0$ and contrast $c \ge 0$. Assume $\det W = W_{EI} W_{IE} - W_{EE} W_{II} > 0$ and $g_E/g_I > W_{EI}/W_{II} > W_{EE}/W_{IE}$, and let $\rho_0 = (\det W)^{-1}\big(W_{II} g_E - W_{EI} g_I,\ W_{IE} g_E - W_{EE} g_I\big)$, which has positive entries by these inequalities.

**Theorem (Ahmadian, Rubin and Miller, 2013).** Under the hypotheses above: (i) there is $c_0 > 0$ such that for $0 < c < c_0$ the network has a unique fixed point $r^\ast(c)$ in the ball $\{|r|_\infty \le 2k (c |g|_\infty)^n\}$, it is linearly stable, and $r^\ast(c) = k (c g)^n (1 + o(1))$ componentwise; (ii) there is $c_1$ such that for $c > c_1$ the network has a fixed point

$$
r^\ast(c) = c\, \rho_0 + O\big(c^{1/n}\big) \qquad (c \to \infty) ,
$$

which is linearly stable for all large $c$ if $\tau_I W_{EE}\, \rho_{0,E}^{(n-1)/n} < \tau_E W_{II}\, \rho_{0,I}^{(n-1)/n}$; (iii) with the effective excitatory gain $G_E = n k^{1/n} (r_E^\ast)^{(n-1)/n}$, one has $G_E W_{EE} \to 0$ as $c \to 0$ and $G_E W_{EE} \to \infty$ as $c \to \infty$, so the excitatory subnetwork with inhibition frozen is linearly stable at weak input and linearly unstable at strong input, unconditionally; if in addition the strong-input fixed point of the full network is linearly stable, for instance under the inequality in (ii), the network is inhibition-stabilized there. Without that inequality the strong-input branch can be unstable (e.g. $W_{EE} = W_{II} = W_{IE} = 1$, $W_{EI} = 2$, $g = (3,1)$, $n = 2$, $\tau_E = 1$, $\tau_I = 10$). These follow from contraction near $0$ for small $c$, the implicit function theorem for $W_{\mathrm{eff}}\rho + g = c^{-(n-1)/n}(\rho/k)^{1/n}$ at $\rho_0$ for large $c$ (with $W_{\mathrm{eff}}$ the signed weight matrix, $\det W_{\mathrm{eff}} = \det W$), and the trace and determinant of the Jacobian; global uniqueness for all $c$ is not claimed.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Power-law rate network and the scaling of fixed points with input strength.
2. Existence, uniqueness and stability conditions on the weight matrix.
3. Transition from supralinear to sublinear response and to the inhibition-stabilized regime.

## Sources

- [Y. Ahmadian, D. B. Rubin and K. D. Miller, *Analysis of the stabilized supralinear network*, Neural Comput. 25 (2013), 1994-2037](https://doi.org/10.1162/NECO_a_00472)
