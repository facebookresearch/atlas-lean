# Probabilistic serial with quotas

For a finite set $N$ of agents with strict preferences over a finite set $A$ of object types, positive integer object supplies totaling at least $|N|$, and unit demand, probabilistic serial assigns each agent the amounts consumed by simultaneous eating at unit speed over $[0,1]$. Each agent consumes their favorite object type with remaining supply and switches when it is exhausted.

## Idea

Simultaneous consumption turns an ordinal ranking into fractional shares without first choosing a lottery over priority orders. All agents treat copies of the same type as identical. A null object with at least $|N|$ copies represents remaining unassigned; types ranked below it are unacceptable.

Write $\mathcal{P}$ for the strict preferences over the object types $A$ and $\mathcal{R}$ for the random assignments of those types to the agents $N$. A mechanism $\varphi : \mathcal{P}^N \to \mathcal{R}$ satisfies a property of assignments if, at each profile $\succ$, its outcome $\varphi(\succ)$ has the property at $\succ$. One assignment stochastically dominates another at $\succ$ if this comparison holds for each agent's two allocations under that agent's preference.

## Statements

- [Probabilistic serial mechanism with quotas](probabilistic-serial-mechanism-with-quotas.md)
- [Supplies of object types](supply.md)
- [Random assignment](is-random-assignment.md)
- [Mechanism](is-mechanism.md)
- [Upper contour set](upper-contour.md)
- [Surplus](surplus.md)
- [Stochastic dominance](stoch-dominates.md)
- [Sd-efficiency](is-sdefficient.md)
- [Non-wastefulness](is-non-wasteful.md)
- [Sd-envy-freeness](is-sdenvy-free.md)
- [Ordinal fairness](is-ordinally-fair.md)
- [Weak invariance](is-weakly-invariant.md)
- [Truncations and weak truncation robustness](truncations-and-weak-truncation-robustness.md)
- [Weak invariance and weak truncation robustness](weak-invariance-and-weak-truncation-robustness.md)

## Related topics

- [Random assignment](../../social-choice/random-assignment/README.md): the equal-numbers, unit-supply setting.

## Sources

- Tadashi Hashimoto, Daisuke Hirata, Onur Kesten, Morimitsu Kurino and M. Utku Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", Theoretical Economics 9 (2014), 253–277, Sections 2–4 and 6. <https://doi.org/10.3982/TE1010>
