# Bi-exponential and alpha-function synaptic conductance kernels

For distinct positive rise and decay time constants, the two-stage synaptic conductance filter has a unique closed-form bi-exponential impulse response with an exact peak time, and its confluent equal-time-constant limit is the alpha-function kernel.

**Theorem.** Let $\tau_r > 0$ and $\tau_d > 0$ be rise and decay time constants and let $A > 0$. Consider the causal linear second-order synaptic filter $(u, g)$ on $[0, \infty)$ driven by an impulse at $t = 0$:

$$
\tau_r \dot{u} = -u, \quad u(0) = \frac{A}{\tau_r}, \qquad \tau_d \dot{g} = -g + u, \quad g(0) = 0.
$$

1. If $\tau_r \ne \tau_d$, the unique solution for $t \ge 0$ is the *bi-exponential kernel*

    $$
    g(t) = \frac{A}{\tau_d - \tau_r}\bigl(e^{-t/\tau_d} - e^{-t/\tau_r}\bigr),
    $$

    which is strictly positive on $(0, \infty)$, satisfies $\int_0^\infty g(t)\, dt = A$, and attains its unique global maximum on $(0, \infty)$ at

    $$
    t_{\mathrm{peak}} = \frac{\tau_r \tau_d}{\tau_d - \tau_r}\ln\frac{\tau_d}{\tau_r} > 0.
    $$

2. In the confluent limit $\tau_r \to \tau_d = \tau > 0$ (and directly solving the ODE at $\tau_r = \tau_d = \tau$), the impulse response is the *alpha function*

    $$
    g_\alpha(t) = \frac{A}{\tau^2}\, t\, e^{-t/\tau} \qquad (t \ge 0),
    $$

    which satisfies $\int_0^\infty g_\alpha(t)\, dt = A$ and attains its unique maximum $g_\alpha(\tau) = A / (e\tau)$ at $t_{\mathrm{peak}} = \tau$.

The filter is the depot-to-central cascade of first-order oral absorption with bioavailability $F = 1$, dose $D = A/\tau_d$, absorption rate $k_a = 1/\tau_r$ and elimination rate $k = 1/\tau_d$: $g$ is the distinct-rate central amount when $\tau_r \ne \tau_d$ and the equal-rate central amount when $\tau_r = \tau_d$. The closed forms, their uniqueness from $g(0) = 0$ and the integrals $\int_0^\infty g = \int_0^\infty g_\alpha = A$ are those proved results; strict positivity, the peak times and their uniqueness, the peak value and the confluent limit are this page's own.

**Derivation.** Solving $\tau_r \dot{u} = -u$ gives $u(t) = (A/\tau_r)e^{-t/\tau_r}$, and integrating with the integrating factor $e^{t/\tau_d}$ yields $g(t)$ directly for $\tau_r \ne \tau_d$ and $g_\alpha(t)$ for $\tau_r = \tau_d$. Differentiating $g$ shows $g'(t) = 0$ if and only if $(1/\tau_r)e^{-t/\tau_r} = (1/\tau_d)e^{-t/\tau_d}$, which has the unique positive root $t_{\mathrm{peak}}$ with $g'(t) > 0$ for $t < t_{\mathrm{peak}}$ and $g'(t) < 0$ for $t > t_{\mathrm{peak}}$. Note that $t_{\mathrm{peak}}$ is symmetric in $(\tau_r, \tau_d)$ and strictly positive because $\tau_d - \tau_r$ and $\ln(\tau_d/\tau_r)$ always share the same sign.

## Expansion

Statement prerequisites:

- [Central amount at distinct absorption and elimination rates](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount.md)
- [Central amount at equal absorption and elimination rates](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount-equal.md)

Proof prerequisites:

- [Central amount at distinct absorption and elimination rates](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount.md)
- [Distinct-rate central equation](../../../../../pharmacokinetics/first-order-oral-absorption/central-deriv-distinct.md)
- [A solution of the central equation from zero is the canonical amount](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount-canonical-eq-of-forall-ha.md)
- [At distinct rates the canonical central amount is the closed form](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount-canonical-eq-distinct.md)
- [Absorption AUC, distinct rates](../../../../../pharmacokinetics/first-order-oral-absorption/auc-distinct-amount.md)
- [Central amount at equal absorption and elimination rates](../../../../../pharmacokinetics/first-order-oral-absorption/central-amount-equal.md)
- [Equal-rate central equation](../../../../../pharmacokinetics/first-order-oral-absorption/central-deriv-equal.md)
- [Absorption AUC, equal rates](../../../../../pharmacokinetics/first-order-oral-absorption/auc-equal-amount.md)

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 5, §5.8, Eqs. (5.34)–(5.37). <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 7, §7.1. <https://doi.org/10.1007/978-0-387-87708-2>
