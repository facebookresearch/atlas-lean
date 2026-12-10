# Stable schedule matchings

There are finite disjoint sets $F$ of firms and $W$ of workers and a bound matrix $B = (b(fw))$ with nonnegative entries, integer if the market is discrete. A *matching* is an $F \times W$ matrix $X = (x(fw))$ with $0 \le X \le B$ (integer in the discrete case), where $x(fw)$ is the time worker $w$ works for firm $f$; $x(f)$ is its $f$-row and $x(w)$ its $w$-column. Each firm $f$ has a consistent, persistent and continuous [schedule choice function](schedule-choice-functions-and-revealed-preference.md) $C_f$ on the vectors indexed by $W$ bounded by the row $b(f)$, of the domain type of [closure and satiation of schedules](closure-and-satiation-of-schedules.md), with acceptable schedules $A_f$; each worker $w$ has such a $C_w$ on vectors indexed by $F$ bounded by the column $b(w)$, with acceptable schedules $A_w$. $C_F$ and $C_W$ apply these row by row and column by column.

- $X$ is *acceptable* if $x(f) \in A_f$ for every firm and $x(w) \in A_w$ for every worker.
- An acceptable $X$ is *stable* if, for every pair $f, w$, either $x(f)$ is $w$-satiated for $C_f$ or $x(w)$ is $f$-satiated for $C_w$.
- $X \succeq_W Y$ if $x(w) \succeq_w y(w)$ in revealed preference for every worker, and $\succeq_F$ likewise for firms.

When every bound is $1$ on the integer points this is many-to-many matching with substitutable choices, and a pair with neither entry satiated is a blocking pair.

## Depends on

- [Closure and satiation of schedules](closure-and-satiation-of-schedules.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3, the definitions of matchings, acceptability, group preference and stability; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
