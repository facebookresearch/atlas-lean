# Innovation supply and benefit

Time is discrete with an infinite horizon, and two firms discount by $\delta \in (0, 1)$. In each period one firm is the
incumbent and the other the potential entrant. At the start of a period the potential entrant chooses an R&D rate
$\phi \in [0, 1]$ at cost $c(\phi)$, where $c$ is twice differentiable with $c' > 0$ and $c'' > 0$; with probability $\phi$ it
innovates, enters and competes with the incumbent in that period, and becomes the incumbent in the next period, the
former incumbent becoming the potential entrant. An antitrust policy is a real parameter $a$; in a period with entry the
incumbent earns $\pi_I(a)$ and the entrant $\pi_E(a)$, and an incumbent facing no entry earns $\pi_m(a)$, all
differentiable in $a$, with $\pi_E'(a) > 0$: a higher $a$ is more *protective*, raising the entrant's profit in the period
of entry.

In a stationary Markov perfect equilibrium with innovation rate $\phi$, the values $V_I$ of an incumbent and $V_E$ of a
potential entrant at the start of a period satisfy

$$V_I = \pi_m(a) + \delta V_I + \phi\bigl[\pi_I(a) - \pi_m(a) + \delta(V_E - V_I)\bigr], \qquad
V_E = \delta V_E + \phi\bigl[\pi_E(a) + \delta(V_I - V_E)\bigr] - c(\phi).$$

Subtracting the second equation from the first gives

$$(1 - \delta + 2\delta\phi)(V_I - V_E) = \phi\,\pi_I(a) + (1 - \phi)\,\pi_m(a) - \phi\,\pi_E(a) + c(\phi),$$

and $1 - \delta + 2\delta\phi > 0$ because $\delta < 1$. So the *innovation prize* $w = \pi_E(a) + \delta(V_I - V_E)$ equals the
*innovation benefit*

$$W(\phi, a) = \pi_E(a) + \delta\,\frac{\phi\,\pi_I(a) + (1 - \phi)\,\pi_m(a) - \phi\,\pi_E(a) + c(\phi)}{1 - \delta + 2\delta\phi}.$$

The *innovation supply* is $F(w) = \arg\max_{\phi \in [0, 1]}\{\phi w - c(\phi)\}$, the entrant's optimal R&D rate for a
prize $w$. An *equilibrium innovation rate* under policy $a$ is a $\phi \in [0, 1]$ with $\phi = F(W(\phi, a))$.

## Depends on

None.

## Proof depends on

None: the formula for the innovation benefit above is algebra on this page's two value equations.

## Sources

- I. Segal and M. D. Whinston, "Antitrust in innovative industries", *American Economic Review* 97(5):1703–1730, 2007, <https://doi.org/10.1257/aer.97.5.1703>, Section I: the model (p. 1705 and footnote 5), the profits and protectiveness (p. 1706), the value equations
  (VI) and (VE), the innovation prize and supply, and the innovation benefit (IB), p. 1706.
