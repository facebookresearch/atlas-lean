# Contracting with diversely naive agents

A principal offers each of a continuum of agents access to actions `$a \in [0, 1]$`, which costs the principal `$c(a)$` with `$c$` increasing on `$[0, 1]$`. An agent must sign a contract in period 1 to choose an action in period 2; without one he takes the default `$a = 0$`. A _contract_ is a function `$t$` on `$[0, 1]$` giving the transfer from the agent to the principal for each period-2 action, with `$t(a) = \infty$` standing for an action excluded by the contract, transfers real or `$\infty$`. Preferences are quasilinear. The agent's period-1 utility from period-2 actions is a continuous `$u$` on `$[0, 1]$` with `$u(0) = 0$`. The principal believes that in period 2 the agent's utility will be a continuous `$v$` on `$[0, 1]$`; an agent of type `$\theta \in [0, 1]$` believes it stays `$u$` with probability `$\theta$` and becomes `$v$` with probability `$1 - \theta$`. Types are private and distributed according to a continuous distribution function `$F$` with support `$[0, 1]$`, strictly increasing on `$[0, 1]$`.

Facing `$t$`, an agent chooses `$a^v \in \arg\max_a [v(a) - t(a)]$` if his period-2 utility is `$v$`, and `$a^u \in \arg\max_a [u(a) - t(a)]$` if it is `$u$`; type `$\theta$` values `$t$` at `$\theta[u(a^u) - t(a^u)] + (1 - \theta)[u(a^v) - t(a^v)]$`. The principal, expecting the agent to act on `$v$`, earns `$t(a^v) - c(a^v)$`, and chooses a menu `$\{t_\theta\}_{\theta \in [0, 1]}$` of contracts, one per reported type, to maximize expected profit over feasible menus with integrable profit subject to participation (each type's period-1 value at least `$0$`) and self-selection. A contract `$t_\theta$` is _exploitative_ if `$t_\theta(a^v_\theta) > u(a^v_\theta)$`: it charges more for the action actually taken than the agent's period-1 willingness to pay.

**Theorem.** In the optimal menu there is a type `$\hat\theta \in [0, 1]$` such that `$t_\theta$` is exploitative for every `$\theta > \hat\theta$` and not exploitative for every `$\theta < \hat\theta$`.

Exploitation is ordered by naivete: the principal exploits exactly the types above a cutoff, the more naive ones, who underestimate the chance that their tastes change to `$v$`.

## Expansion

Statement prerequisites:

None: the statement introduces every object it uses.

Proof prerequisites:

None: the source proof uses only the model and its own computations.

## Sources

- K. Eliaz and R. Spiegler, "Contracting with diversely naive agents", *Review of Economic Studies* 73(3) (2006), 689–714, <https://doi.org/10.1111/j.1467-937x.2006.00392.x>: Section 2 (model), Section 3 (constraints, Observation 1, Definition 1) and Proposition 1 with its proof. Read in the published version.
