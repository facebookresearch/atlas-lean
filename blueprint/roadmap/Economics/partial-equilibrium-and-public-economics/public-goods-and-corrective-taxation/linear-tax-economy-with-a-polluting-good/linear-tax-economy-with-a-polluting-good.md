# The linear-tax economy with a polluting good

A mass $N > 0$ of individuals is indexed by ability $n$ in a set $\mathcal{N}$ with distribution $F$. Individual $n$ has the strictly
quasi-concave utility $u(c_n, q_n, l_n, E)$ of clean consumption $c_n$, polluting consumption $q_n$, labor $l_n$ and environmental
quality $E$, with $u_c, u_q, -u_l, u_E > 0$ and $u_{cc}, u_{ll}, u_{qq}, u_{EE} < 0$; all goods are non-inferior, and the marginal utility of income is decreasing (an assumption of its own:
it does not follow from $u_{cc} < 0$). Facing a linear
labor-income tax $t$, a pollution tax $\tau$ and a non-individualized transfer $T$, individual $n$ maximizes utility subject to
$c_n + (1 + \tau) q_n = (1 - t)\,n l_n + T$, taking $E$ as given; $\lambda_n$ is the private marginal utility of income and
$z_n = n l_n$. Environmental quality is $E = E_0 - \alpha N \int q_n\,dF(n)$ with $E_0, \alpha > 0$.

The government maximizes $N \int \Psi(u_n)\,dF(n)$ with $\Psi' > 0$, $\Psi'' \le 0$, subject to
$N \int (t z_n + \tau q_n)\,dF(n) = N T + R$ for an exogenous revenue requirement $R$, treating $E$ as a control subject to the environmental technology, with multipliers
$\eta$ (public funds) and $\mu$ (environmental quality) in the Lagrangian

$$\int \Psi(v_n)\,dF + \eta\big(\int (t z_n + \tau q_n)\,dF - T - R/N\big) - \mu\big((E - E_0)/N + \alpha\int q_n\,dF\big),$$

where $v_n$ is indirect utility. At a
policy $(T, t, \tau, E)$ with $E > 0$, $l_n, q_n, z_n > 0$, and positive averages $\bar\lambda^*$, $\bar z$, $\bar q$ and $\overline{u_E/u_c}$:

- the *social marginal value of income* of $n$ is

    $$\lambda^*_n = \Psi'\lambda_n + \eta t n\,\partial l_n/\partial T + (\eta\tau - \alpha\mu)\,\partial q_n/\partial T,$$

    with average $\bar\lambda^* = \int \lambda^*_n\,dF$, and the *Diamond-based marginal cost of public funds* is $\mathrm{MCF} = \eta/\bar\lambda^*$;

- the *distributional characteristics* are $\xi_l = -\mathrm{cov}[\lambda^*_n, z_n]/(\bar\lambda^* \bar z)$,
  $\xi_q = -\mathrm{cov}[\lambda^*_n, q_n]/(\bar\lambda^* \bar q)$ and

    $$\xi_E = -\mathrm{cov}[\lambda^*_n, u_E/u_c]/(\bar\lambda^* \overline{u_E/u_c}),$$

    bars denoting averages under $F$;

- the compensated elasticities are $\varepsilon_{lt} = (\partial l^*_n/\partial t)(1 - t)/l_n$, $\varepsilon_{qt} = (\partial q^*_n/\partial t)(1 - t)/q_n$,
  $\varepsilon_{l\tau} = (\partial l^*_n/\partial\tau)(1 + \tau)/l_n$, $\varepsilon_{q\tau} = (\partial q^*_n/\partial\tau)(1 + \tau)/q_n$,
  $\varepsilon_{lE} = (\partial l^*_n/\partial E)E/l_n$ and $\varepsilon_{qE} = (\partial q^*_n/\partial E)E/q_n$, where starred derivatives are
  compensated, defined by the Slutsky equations

    $$\partial x_n/\partial t = \partial x^*_n/\partial t - n l_n\,\partial x_n/\partial T,$$

    $$\partial x_n/\partial\tau = \partial x^*_n/\partial\tau - q_n\,\partial x_n/\partial T$$

    and

    $$\partial x_n/\partial E = \partial x^*_n/\partial E + (u_E/u_c)\,\partial x_n/\partial T$$

    for $x = l, q$;

- $\gamma_n = (1 + \tau) q_n/((1 - t) z_n)$ is the net expenditure share of polluting goods, and for any $y_n$ the earnings-weighted
  average is $\overline{y}^{\,z} = \int y_n z_n\,dF / \int z_n\,dF$; write $\bar\gamma = \overline{\gamma}^{\,z}$, $\bar\varepsilon_{xj} = \overline{\varepsilon_{xj}}^{\,z}$
  and

    $$\overline{\gamma\varepsilon_{qj}} = \overline{\gamma_n \varepsilon_{qj,n}}^{\,z};$$

    finally $\delta = (1 - t)\int z_n\,dF/E$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Bas Jacobs and Ruud A. de Mooij, "Pigou meets Mirrlees: On the irrelevance of tax distortions for the second-best Pigouvian tax", *Journal of Environmental Economics and Management* 71 (2015), 90–108, <https://doi.org/10.1016/j.jeem.2015.01.003>, section "Model" (households (1)–(4), environmental quality (5), government (6)–(7)) and section
  "Optimal linear taxation" ((8), the Slutsky equations after (12), Definitions 2–5 and the averages defined after Proposition 2). The positivity conditions on the quantities and averages in denominators are added so that the ratios are defined.
  The decreasing marginal utility of income is the source's assumption (section "Model" and its footnote 9). The source also assumes that the optimal tax problem has an interior solution at which the second-order conditions hold (footnote 12); the definitions on this page do not use that assumption.
