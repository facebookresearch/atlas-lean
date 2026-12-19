# Time-optimal dosing with drug-induced resistance

The sensitive–resistant tumour model asks how long the total tumour volume
can stay at or below the critical volume $V_c$, starting from a fixed initial
state. The control set is $[0,M]$, where $M>0$ is the maximum dose. The
[model parameters](../params-6.md) give the bounds on these quantities and
on the conversion, growth and cytotoxicity coefficients. The
[admissible-dose definition](../is-admissible-5.md) uses Borel-measurable
controls on $\mathbb R$ that satisfy the bounds at every time; the paper
uses Lebesgue-measurable controls on nonnegative time. The [trajectory](../is-trajectory.md)
is defined by the integrated equations on nonnegative time. The
[time-optimality definition](../is-time-optimal.md) compares feasible horizons
from the same initial state; it does not assert that an optimizer exists.

- **Dynamics.** The [untreated field](../drift-3.md) and [dose field](../dose-field.md)
  give the sensitive and resistant rates. See [forward invariance](../mem-simplex.md)
  and [asymptotic resistance](../tendsto-resistant.md) for the corresponding
  properties of trajectories.
- **On the critical line.** See [constant tumour volume](../tumour-volume-const-iff.md),
  the [boundary control on the critical line](../boundary-control-of-tumour-volume-eq.md),
  its [feasibility](../boundary-control-le-iff.md) and [lower bound](../div-le-boundary-control.md),
  and [the dose bound that rules out holding](../not-hold-of-lt.md).
- **Before the critical line.** The [maximum-principle statement](../exists-is-extremal-lift-of-is-time-optim.md)
  concerns [extremal lifts](../is-extremal-lift.md) on truncated intervals
  strictly before the first hit. The [singular-line result](../line-of-switching-function-eq-zero.md),
  [absence of singular arcs when induction is zero and spontaneous conversion is positive](../not-singular-of-alpha-eq-zero.md),
  and [bang–bang statement under the standing assumption](../bang-bang-before-critical-line.md)
  distinguish the location of singular arcs from their exclusion in the
  relevant regimes. The [standing assumption](../standing-assumption-iff.md)
  for positive induction uses the singular-line coefficients [$a$](../line-a.md),
  [$b$](../line-b.md) and [$c$](../line-c.md).
- **Switching structure.** The [synthesis statement](../has-switching-structure-of-is-time-optim.md)
  specifies the hypotheses for the pattern $(YX)^n u_p Y$, where $Y$ is
  maximal dose, $X$ is no dose, and $u_p$ is the [boundary feedback](../boundary-control.md).
  See the [definition of that structure](../has-switching-structure.md) for
  the almost-everywhere convention and arcs with equal endpoints.

## Sources

- J. M. Greene, C. Sanchez-Tapia and E. D. Sontag, "Mathematical details on a cancer resistance model", Frontiers in Bioengineering and Biotechnology 8 (2020), 501, Sections 2–5, in particular Eqs. (4), (18), (37)–(39), (49) and (74), Propositions 3 and 10, and Theorems 1, 6 and 13–17, <https://doi.org/10.3389/fbioe.2020.00501>, PMCID: PMC7325889.
