# Stable schedule matchings form a lattice

In a market of [stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md) whose choice functions are all [size monotone](size-monotone-choice-functions.md), the stable matchings form a lattice under $\succeq_F$ and under $\succeq_W$. For stable $X, X'$, the least upper bound under $\succeq_F$ is the matching $X \curlyvee_F X'$ of rowwise joins, which equals $X \curlywedge_W X'$, and the greatest lower bound is $X \curlywedge_F X' = X \curlyvee_W X'$, with the notation of [firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md). Under $\succeq_W$ the roles are exchanged.

## Depends on

- [Firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md)

## Proof depends on

- [Satiation passes to revealed-preference joins and meets](../../many-to-many-stability/satiation-passes-to-revealed-preference-joins-and-meets.md)
- [Firms and workers have opposed interests over stable schedule matchings](../../many-to-many-stability/firms-and-workers-have-opposed-interests-over-stable-schedule-matchings.md)

$\succeq_F$ is a partial order on matchings, since it is one rowwise. Let $X, X'$ be stable and $X^F = X \curlyvee_F X'$.

*$X^F$ is acceptable.* Its rows are joins, hence acceptable to the firms. It equals $X \curlywedge_W X'$, whose columns are meets, hence acceptable to the workers.

*$X^F$ is stable.* Suppose $x^F(f)$ is not $w$-satiated. A join is satiated when either term is, so neither $x(f)$ nor $x'(f)$ is $w$-satiated. By stability of $X$ and $X'$, both $x(w)$ and $x'(w)$ are $f$-satiated, so their meet $x(w) \curlywedge_w x'(w)$ is $f$-satiated. That meet is the $w$-column of $X^F$, so the pair $f, w$ has a satiated side.

*Least upper bound.* $X^F \succeq_F X$ and $X^F \succeq_F X'$ rowwise. If $Z$ is stable with $Z \succeq_F X$ and $Z \succeq_F X'$, then each row $z(f)$ is an upper bound of $x(f)$ and $x'(f)$, so $z(f) \succeq_f x(f) \curlyvee_f x'(f)$, and $Z \succeq_F X^F$.

*Greatest lower bound.* The same argument with firms and workers exchanged shows that $X \curlyvee_W X'$ is stable and is the least upper bound under $\succeq_W$. It equals $X \curlywedge_F X'$, whose rows are the meets, so it is a lower bound of $X$ and $X'$ under $\succeq_F$, and any stable lower bound $Z$ has rows $z(f) \preceq_f x(f) \curlywedge_f x'(f)$. By polarity, the $\succeq_W$ lattice is the $\succeq_F$ lattice turned upside down.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.3, Theorem 5 and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
