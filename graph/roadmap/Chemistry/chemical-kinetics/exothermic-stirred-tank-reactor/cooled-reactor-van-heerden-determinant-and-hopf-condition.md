# Cooled-reactor van Heerden determinant and Hopf eigenvalue crossing

Consider the [cooled Arrhenius stirred-tank reactor](cooled-cstr-steady-states-and-heat-balance.md) with $a > 0$,
$B > 0$, $A \ge 0$, $b \ge 0$, $h \ge 0$, $c_{\mathrm{in}} \ge 0$, $T_{\mathrm{in}} > 0$, and $T_c > 0$. At any
steady state $(c_s, T_s) \in \mathbb{R} \times (0, \infty)$ with Jacobian $J = J(c_s, T_s)$ from
[Jacobian matrix and linearized stability of a nonisothermal stirred-tank steady state](jacobian-and-linearized-stability-of-the-nonisothermal-reactor.md),
write $k_s = k(T_s) = A e^{-B/T_s}$ and $\eta_s = k_s c_s B / T_s^2$.

1. **van Heerden slope and coolant-locus determinant identities.** At $(c_s, T_s)$,

    $$\det J = (a + k_s)\,\big(Q_{\mathrm{rem}}'(T_s) - Q_{\mathrm{gen}}'(T_s)\big),$$

    where $Q_{\mathrm{gen}}(T) = b\,k(T)\,\frac{a\,c_{\mathrm{in}}}{a + k(T)}$ and $Q_{\mathrm{rem}}(T) = a(T - T_{\mathrm{in}}) + h(T - T_c)$.
    In particular, $\det J > 0$ holds if and only if $Q_{\mathrm{rem}}'(T_s) > Q_{\mathrm{gen}}'(T_s)$, and when $h > 0$,

    $$\det J = h\,(a + k_s)\,\frac{dT_c^{\mathrm{ss}}}{dT}(T_s).$$

2. **Exact criterion for purely imaginary nonzero Jacobian eigenvalues.** Across all steady states,

    $$\det J = h\,k_s - a^2 - a\,\operatorname{tr} J.$$

    Consequently, $J$ has a pair of nonzero purely imaginary eigenvalues ($\operatorname{tr} J = 0$ and $\det J > 0$)
    if and only if

    $$b\,k_s c_s \frac{B}{T_s^2} = 2a + h + k_s \qquad\text{and}\qquad h\,k_s > a^2,$$

    in which case the eigenvalues are $\pm i\sqrt{h\,k_s - a^2}$. In particular, external cooling $h > 0$ is necessary
    for purely imaginary Jacobian eigenvalues, since $h = 0$ forces $\det J = -a^2 < 0$ whenever $\operatorname{tr} J = 0$.

3. **Transverse imaginary-axis crossing along the coolant locus.** Suppose $h > 0$ and at some $T_0 > 0$, setting
   $c_s(T) = a\,c_{\mathrm{in}} / (a + k(T))$, the steady state $(c_s(T_0), T_0)$ at coolant temperature
   $T_{c,0} = T_c^{\mathrm{ss}}(T_0)$ satisfies the two conditions of part 2 together with

    $$\left.\frac{d}{dT}\operatorname{tr} J\big(c_s(T), T\big)\right|_{T = T_0} \ne 0.$$

    Then near $T_{c,0}$, the steady-state temperature branch $T_s(T_c)$ is uniquely defined, smooth, and strictly increasing
    with $T_s(T_{c,0}) = T_0$, and the eigenvalues of $J(c_s(T_s(T_c)), T_s(T_c))$ form a complex-conjugate pair whose
    real part crosses $0$ with nonzero derivative at $T_c = T_{c,0}$, passing transversely through $\pm i\sqrt{h\,k(T_0) - a^2}$.

## Depends on

- [Steady states and heat balance of the cooled Arrhenius stirred-tank reactor](cooled-cstr-steady-states-and-heat-balance.md)
- [Jacobian matrix and linearized stability of a nonisothermal stirred-tank steady state](jacobian-and-linearized-stability-of-the-nonisothermal-reactor.md)
- [Eigenvalues of a planar matrix family crossing the imaginary axis](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eigenvalues-cross-imaginary-axis.md)

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

Verify the determinant and trace algebra directly from the entries of $J$ and $Q_{\mathrm{gen}}'(T_s)$, and apply the
one-dimensional inverse function theorem to $T_c^{\mathrm{ss}}$ at $T_0$ where $(T_c^{\mathrm{ss}})'(T_0) = \det J / (h(a + k(T_0))) > 0$,
followed by the planar imaginary-axis crossing lemma.

## Remarks

Beyond the eigenvalue crossing itself, Rawlings and Ekerdt (Section 6.3.3, pp. 303–314) and Hedengren (Section 2.4.2,
pp. 30–31) illustrate sustained limit-cycle oscillations in the cooled regime ($h > 0$) on the upper steady-state
branch past the Hopf crossing $\operatorname{tr} J = 0$, $\det J > 0$.

## Sources

- Derived here from the cooled reactor balances and Jacobian in J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>, Section 6.3.2–6.3.3, Equations (6.39)–(6.46), pp. 295–304, and J. D. Hedengren, *Exothermic Reactor Simulator for Temperature Control Across an Ignition Boundary*, chapter 2 in *Nonlinear Dynamics, Oscillations, and Stabilization*, volume 7 of *Interactive Control Engineering: Principles and Applications*, Advanced Process Solutions, LLC, 2026, CC BY 4.0, <https://apmonitor.com/apps/books/v07-nonlinear-stabilization/reactor.pdf>, Section 2.4, Equations (2.8)–(2.11), pp. 29–31, together with [Eigenvalues of a planar matrix family crossing the imaginary axis](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eigenvalues-cross-imaginary-axis.md).
- Background on dynamic classification of the cooled CSTR: A. Uppal, W. H. Ray and A. B. Poore, On the dynamic behavior of continuous stirred tank reactors, *Chemical Engineering Science* 29 (1974) 967–985 (not read; unverified).
