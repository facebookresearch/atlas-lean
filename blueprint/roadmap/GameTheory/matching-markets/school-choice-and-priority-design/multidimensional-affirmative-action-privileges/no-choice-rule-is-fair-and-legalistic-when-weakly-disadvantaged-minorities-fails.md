# No choice rule is both fair and legalistic when weakly disadvantaged minorities fails

In [college admission with multidimensional privileges](college-admission-with-multidimensional-privileges.md), fix a program $p$ whose reserved seats make up its capacity, $\sum_t q^t_p = q_p$ over all privilege vectors $t$, and for which $|X_{p,t}| \ge q^t_p$ for every $t$. Suppose some $Y \subseteq X$ violates weakly disadvantaged minorities at $p$ through vectors $t' < t$ with $q^{t'}_p \ge 1$: $|Y_{p,t}| > q^t_p$, and some student in $s(Y_{p,t'})$ has a lower grade at $p$ than the student with the $(q^t_p + 1)$-th highest grade at $p$ among $s(Y_{p,t})$. Then no choice function $C_p$ is fair and legalistically satisfies the affirmative action objectives at $p$.

The source states this for every problem with $|X_{p,t}| \ge q^t_p$ for all $p$ and $t$. The page assumes that the reserved seats of $p$ add up to $q_p$, $q^{t'}_p \ge 1$, and there is a set $Y' \subseteq X_p$ with at most one contract per student containing the $q^t_p + 1$ top-grade contracts of $Y_{p,t}$, $q^{t'}_p$ contracts of $X_{p,t'}$ including the lower-grade contract of $Y_{p,t'}$, and $q^{t''}_p$ contracts of $X_{p,t''}$ for each remaining vector $t''$.

## Depends on

- [College admission with multidimensional privileges](college-admission-with-multidimensional-privileges.md)

## Proof depends on

None beyond the statement prerequisites.

Let $x \in Y_{p,t}$ be the contract of the student with the $(q^t_p + 1)$-th highest grade at $p$ among $s(Y_{p,t})$, and $x' \in Y_{p,t'}$ a contract whose student has a lower grade at $p$ than $x_S$. Take $Y' \subseteq X_p$ with at most one contract per student consisting of the contracts in $Y_{p,t}$ of the $q^t_p + 1$ students with the highest grades among $s(Y_{p,t})$, $q^{t'}_p$ contracts in $X_{p,t'}$ including $x'$, and $q^{t''}_p$ contracts in $X_{p,t''}$ for every other vector $t''$.

Let $C_p$ legalistically satisfy the affirmative action objectives. For every vector other than $t$, $Y'$ has exactly $q^{t''}_p$ contracts with that vector, so $C_p(Y')$ contains all of them, $x'$ included. As $C_p(Y')$ has at most $q_p = \sum_{t''} q^{t''}_p$ contracts, it contains at most $q^t_p$ of the $q^t_p + 1$ contracts with vector $t$, so it rejects one of them, $z$. The student $z_S$ has a grade at $p$ at least that of $x_S$, hence higher than that of $x'_S$, and $z_T = t \ge t' = x'_T$. So $C_p(Y')$ is not fair, and $C_p$ is not fair.

## Sources

- Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The Brazilian affirmative action case", American Economic Journal: Microeconomics (2021), Proposition 2 (Section IV) and its proof (Appendix); read in the authors' accepted manuscript. <https://doi.org/10.1257/mic.20170364>
