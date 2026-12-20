# Bayesian implementation under nonexclusive information

Postlewaite and Schmeidler showed that when each agent's information is known to the other agents collectively, the multiplicity problem of Bayesian mechanisms is resolved by a monotonicity condition: incentive-compatible, Bayesian-monotonic social choice sets become Bayesian implementable with three or more agents.

**Setting.** Use the notation of [Bayesian monotonicity](bayesian-monotonicity.md) with $n\ge 3$ agents, finite type sets, support $T$ and a common prior with positive marginals. Information is nonexclusive if for every agent $i$ and all $t,t'\in T$,

$$
t_{-i}=t'_{-i}\ \Longrightarrow\ t_i=t'_i ,
$$

so the types of the other agents determine agent $i$'s type. A social choice set $F$ satisfies Bayesian no veto power if every SCF $x$ such that, at each $t\in T$, $x(t)$ maximizes $u_i(\cdot,t)$ over $A$ for at least $n-1$ agents belongs to $F$. Incentive compatibility, closure and Bayesian implementation are as in [Jackson's characterization](jackson-bayesian-implementation.md).

**Theorem (Postlewaite and Schmeidler 1986).** Suppose information is nonexclusive and $n\ge 3$. If a social choice set $F$ satisfies incentive compatibility, closure, Bayesian monotonicity and Bayesian no veto power, then $F$ is Bayesian implementable.

## Depends on

- [Bayesian monotonicity](bayesian-monotonicity.md)
- [Jackson characterization of Bayesian implementation](jackson-bayesian-implementation.md)

## Proof depends on

None.

## Expansion

- Nonexclusivity lets the mechanism cross-check each agent's reported type against the reports of the others, so a unilateral misreport is detected whenever the others report truthfully.
- Consistent reports yield the reported SCF in $F$; a detected single deviation gives the deviator access only to test rules that, by Bayesian monotonicity, truthful types do not prefer while deceiving types do.
- Disagreement among several agents triggers an integer game whose equilibria give a top outcome to at least $n-1$ agents at each profile, which Bayesian no veto power places in $F$.

## Sources

- [Postlewaite and Schmeidler, Implementation in differential information economies, Journal of Economic Theory 39 (1986), 14-33](https://doi.org/10.1016/0022-0531(86)90018-9)
