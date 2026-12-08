# Every agent has schedules of one size across stable schedule matchings

In a market of [stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md) whose choice functions are all [size monotone](size-monotone-choice-functions.md), each agent's schedules in all stable matchings have the same size: $|x(a)| = |x'(a)|$ for every firm or worker $a$ and all stable $X, X'$.

Consequently, if some firm's choice function is [quota filling](../../many-to-many-stability/classical-and-diversifying-choice-functions.md) with quota $q$ and the firm has $|x(f)| < q$ in one stable matching $X$, then it has the same schedule $x(f)$ in every stable matching. For college admissions this is the result of Roth and Sotomayor on colleges that do not fill their quotas. The same holds for workers.

## Depends on

- [Stable schedule matchings](../../many-to-many-stability/stable-schedule-matchings.md)
- [Size-monotone choice functions](size-monotone-choice-functions.md)

## Proof depends on

- [Firm joins of stable schedule matchings equal worker meets](firm-joins-of-stable-schedule-matchings-equal-worker-meets.md)
- [Stable schedule matchings form a lattice](stable-schedule-matchings-form-a-lattice.md)

*Equal sizes.* Let $w$ be a worker and $X^W = X \curlyvee_W X'$, $X_W = X \curlywedge_W X'$. Then $x^W(w) \succeq_w x(w) \succeq_w x_W(w)$, and under size monotonicity revealed preference does not decrease size, so $|x^W(w)| \ge |x(w)| \ge |x_W(w)|$. The equality $|x^W(w)| = |x_W(w)|$ of the join-meet result forces $|x(w)| = |x^W(w)|$, and likewise $|x'(w)| = |x^W(w)|$. Firms are handled the same way.

*Unfilled quotas.* Suppose $x'(f) \ne x(f)$ for a stable $X'$. By the first part, $|x'(f)| = |x(f)| = c < q$. Two different vectors of the same size $c$ have a componentwise maximum of size more than $c$, so $|x(f) \vee x'(f)| > c$, and quota filling gives $|C_f(x(f) \vee x'(f))| > c$. But $C_f(x(f) \vee x'(f))$ is the $f$-row of $X \curlyvee_F X'$, which is stable, so the first part gives it size $c$, a contradiction.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.4, Theorem 6 (unisize) and Corollary 3 with their proofs; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
