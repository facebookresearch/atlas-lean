# Mezzetti two-stage efficient mechanism

Mezzetti circumvented the impossibility of efficient design with interdependent values by splitting the mechanism in two: agents report types, the efficient decision is taken, and then agents report their realized payoffs, which are used to pay each agent the others' realized welfare.

**Setting.** There are $n\ge 2$ agents and a set $K$ of decisions. Agent $i$ has a private type $t_i\in T_i$ and quasilinear utility $v_i(k,t)+m_i$, where $v_i$ may depend on all types. After a decision $k$ is taken, agent $i$ privately observes its realized payoff $v_i(k,t)$. Fix an efficient selection $k^*(t)\in\arg\max_k\sum_j v_j(k,t)$.

**Mechanism.** In stage one each agent reports a type $\hat t_i$ and the decision $k^*(\hat t)$ is implemented. In stage two each agent reports a payoff $\hat v_i$, and agent $i$ receives

$$
m_i=\sum_{j\ne i}\hat v_j+h_i(\hat t_{-i})
$$

for arbitrary functions $h_i$.

**Theorem (Mezzetti 2004).** Truthful reporting in both stages is an ex post equilibrium: for every type profile $t$, if the others report truthfully in both stages, agent $i$ cannot gain by misreporting in either stage. Hence the efficient decision $k^*(t)$ is implemented.

**Proof.** In stage two agent $i$'s report does not enter its own transfer, so truthful reporting is weakly optimal. Given truthful second-stage reports by the others, a first-stage report $\hat t_i$ yields

$$
v_i\bigl(k^*(\hat t_i,t_{-i}),t\bigr)+\sum_{j\ne i}v_j\bigl(k^*(\hat t_i,t_{-i}),t\bigr)+h_i(t_{-i}),
$$

which is total welfare at the chosen decision plus a term independent of $\hat t_i$; it is maximized by $\hat t_i=t_i$, since $k^*(t)$ maximizes total welfare at the true profile.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mezzetti, Mechanism Design with Interdependent Valuations: Efficiency, Econometrica 72 (2004), 1617-1626](https://doi.org/10.1111/j.1468-0262.2004.00546.x)
