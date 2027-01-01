# Bayesian implementation under nonexclusive information

Postlewaite and Schmeidler studied the multiplicity problem of Bayesian mechanisms when each agent's information is known to the other agents collectively. This page has a special case: when each agent's own type determines the whole type profile and there are three or more agents, social choice sets satisfying incentive compatibility, closure, Bayesian monotonicity and no veto power at every profile are Bayesian implementable. For nonexclusive information in general these conditions are not enough.

**Setting.** Use the notation of [Bayesian monotonicity](bayesian-monotonicity.md) with $n\ge 3$ agents, finite type sets, support $T$ and a common prior with positive marginals. Information is nonexclusive if for every agent $i$ and all $t,t'\in T$,

$$
t_{-i}=t'_{-i}\ \Longrightarrow\ t_i=t'_i ,
$$

so the types of the other agents determine agent $i$'s type. This holds in particular if each agent's own type determines the profile, that is, if $t_i=t'_i$ implies $t=t'$ for every agent $i$ and all $t,t'\in T$. A social choice set $F$ satisfies no veto power at every profile if for each $t\in T$ every outcome that maximizes $u_i(\cdot,t)$ over $A$ for at least $n-1$ agents is $x(t)$ for some $x\in F$. Incentive compatibility, closure and Bayesian implementation are as in [Jackson's characterization](jackson-bayesian-implementation.md).

**Theorem (special case).** Suppose that $n\ge 3$ and that each agent's own type determines the profile. If a social choice set $F$ satisfies incentive compatibility, closure, Bayesian monotonicity and no veto power at every profile, then $F$ is Bayesian implementable.

**Nonexclusive information in general.**

- Nonexclusivity lets a mechanism cross-check each agent's reported type against the reports of the others: a unilateral misreport leads out of $T$, so it is detected whenever the others report truthfully. If some outcome is worst for all agents at every profile, incentive compatibility is therefore no restriction, since the rules can be extended by this outcome outside $T$.
- The conditions of the theorem are not sufficient if information is merely nonexclusive. In the example with four agents in the remark on [Jackson's characterization](jackson-bayesian-implementation.md) information is nonexclusive, no outcome is best for three agents at any profile, and closure, incentive compatibility and Bayesian monotonicity hold, but the social choice set is not Bayesian implementable.
- In an economic environment with $n\ge3$, closure, incentive compatibility and Bayesian monotonicity are sufficient by Jackson's characterization, for nonexclusive information as for any other.
- For exchange economies Doghmi and Ziad summarize the results of Postlewaite and Schmeidler and of Palfrey and Srivastava in this way: with nonexclusive information and at least three agents, Bayesian monotonicity is necessary and sufficient.

**Question.** Which restrictions on preferences, deviations and no veto power does the source of Postlewaite and Schmeidler use to obtain sufficiency for merely nonexclusive information?

## Depends on

- [Bayesian monotonicity](bayesian-monotonicity.md)
- [Jackson characterization of Bayesian implementation](jackson-bayesian-implementation.md)

## Proof depends on

- [Full characterization of Nash implementation](moore-repullo-nash-characterization.md)

## Expansion

- Every partition of $T$ into two sets is a common-knowledge partition here. So by closure $F$ consists of all rules $x$ with $x(t)\in F(t)$ for all $t\in T$, where $F(t)=\{x(t):x\in F\}$.
- The correspondence $t\mapsto F(t)$ is Maskin monotone. Let $a=x(t)$ with $x\in F$, and let $a\notin F(u)$. The deception $\alpha$ that reports $t$ at $u$ and the truth elsewhere has $x\circ\alpha\notin F$, so Bayesian monotonicity gives an agent $i$, one of her types and a test rule $y$. This type is $u_i$, since at all other types the two inequalities contradict each other. So at $u$ agent $i$ strictly prefers $y(t)$ to $a$, while at $t$ she does not.
- With no veto power at every profile and $n\ge3$, Maskin's theorem, the case $B=A$, $C_i(a,\theta)=L_i(a,\theta)$ of the [full characterization of Nash implementation](moore-repullo-nash-characterization.md), gives a mechanism that implements $t\mapsto F(t)$ in Nash equilibrium. Agreement on a profile $s$ and an outcome in $F(s)$ yields this outcome, a single dissenter has access only to outcomes that are not better for her at $s$, and disagreement among several agents triggers an integer game whose equilibria at the true profile $t$ give a top outcome to at least $n-1$ agents, which no veto power places in $F(t)$.
- Every type knows the profile, so the Bayesian equilibria of this mechanism are the combinations of Nash equilibria at the single profiles, and it implements $F$.

## Sources

- [Postlewaite and Schmeidler, Implementation in differential information economies, Journal of Economic Theory 39 (1986), 14-33](https://doi.org/10.1016/0022-0531(86)90018-9)
- [Doghmi and Ziad, Fault Tolerant Bayesian Implementation in Exchange Economies, MPRA Paper 67392 (2007)](https://mpra.ub.uni-muenchen.de/67392/), Section 1: the summary for exchange economies
