# Moran transitions with environment-dependent fitness

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. The rates in environment $i$ are positive real numbers $a_i$ for mutants (type $A$) and $b_i$ for residents (type $B$).

A state $S$ is the set of sites occupied by mutants. All other sites hold residents. In one step the individual at site $u$ in environment $i$ reproduces with probability proportional to its rate $w_S(u)$, which is $a_i$ if $u\in S$ and $b_i$ otherwise. Its offspring replaces the occupant of a uniformly chosen site $v$, possibly $u$ itself. The offspring inherits its parent's type and takes that type's rate at $v$.

For any two states $S,T$, the transition probability $P_E(S,T)$ is the sum of

$$\frac{w_S(u)}{N\sum_x w_S(x)}$$

over all ordered pairs of sites $(u,v)$ for which $T=S\cup\{v\}$ if $u\in S$ and $T=S\setminus\{v\}$ otherwise. The sum over $x$ runs over all sites.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
