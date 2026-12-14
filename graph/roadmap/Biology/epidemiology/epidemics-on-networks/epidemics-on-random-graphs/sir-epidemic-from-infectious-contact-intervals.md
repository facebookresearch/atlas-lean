# SIR epidemic from importation times, recovery periods and infectious contact intervals

Consider a closed population of $n$ persons $1, \dots, n$. Each person $i$ has an **importation time** $t^0_i \in [0, \infty]$, the first time at which $i$ experiences infectious contact from outside the population ($t^0_i = \infty$ if this never occurs), and a finite **recovery period** $r_i \ge 0$. For each ordered pair $i \ne j$, the **infectious contact interval** $\tau_{ij} \in [0, r_i) \cup \{\infty\}$ is the time from the infection of $i$ to its infectious contact with $j$, with $\tau_{ij} = \infty$ if $i$ never makes infectious contact with $j$.

The epidemic runs as follows. Infection is introduced at time $t_{(1)} = \min_i t^0_i$, in person $i(1)$ attaining this minimum. Once persons $i(1), \dots, i(k)$ have been infected, at times $t_{(1)} \le \dots \le t_{(k)}$, every person $j$ still susceptible has the infectious contact times $t_{i(m)j} = t_{(m)} + \tau_{i(m)j}$, $m \le k$, and the next infection occurs at

$$t_{(k+1)} = \min_{j \in S(t_{(k)})}\min\bigl(t^0_j,\ t_{i(1)j},\ \dots,\ t_{i(k)j}\bigr),$$

where $S(t)$ is the set of persons not infected by time $t$; the epidemic stops after $m$ infections if and only if $t_{(m+1)} = \infty$. Person $i$, infected at time $t_i$, is removed at time $t_i + r_i$. It is assumed that finite infectious contact times are never tied.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>; preprint <https://arxiv.org/abs/q-bio/0610057>, Appendix, Sections A.1 (the general SIR model: recovery periods, infectious contact intervals, importation times) and A.2 (the epidemic algorithm and the assumption of no tied finite infectious contact times).
