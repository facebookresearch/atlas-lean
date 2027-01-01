# Truncations and weak truncation robustness

In the random assignment model with quotas ([Supplies of object types](supply.md), [Random assignment](is-random-assignment.md), [Mechanism](is-mechanism.md)), suppose there is a *null object* $\emptyset \in A$ with $q_\emptyset \ge |N|$, standing for remaining unassigned; an object $a$ is *acceptable* to agent $i$ if $a \succ_i \emptyset$. A preference $\succ'_i$ is a *truncation* of $\succ_i$ if $U(\succ'_i, \emptyset) \subseteq U(\succ_i, \emptyset)$, $\succ_i$ and $\succ'_i$ induce the same order on $U(\succ'_i, \emptyset)$, and every object acceptable under $\succ'_i$ is ranked by $\succ_i$ above every object acceptable under $\succ_i$ but not under $\succ'_i$: it drops a tail of the list of acceptable objects and keeps the relative ranking of those that remain acceptable.

A mechanism $\varphi$ is *weakly truncation robust* if $\varphi_{i,a}(\succ) = \varphi_{i,a}(\succ'_i, \succ_{-i})$ for all $\succ \in \mathcal{P}^N$, $i \in N$ and $a \in A$, whenever $\succ'_i$ is a truncation of $\succ_i$ with $a \succ'_i \emptyset$. It is *individually rational* if $\varphi_{i,a}(\succ) = 0$ whenever $\emptyset \succ_i a$.

## Depends on

- [Supplies of object types](supply.md)
- [Random assignment](is-random-assignment.md)
- [Upper contour set](upper-contour.md)
- [Mechanism](is-mechanism.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Tadashi Hashimoto, Daisuke Hirata, Onur Kesten, Morimitsu Kurino and M. Utku Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", Theoretical Economics 9 (2014), 253–277, Section 6 (Definitions 3 and 4). <https://doi.org/10.3982/TE1010>
