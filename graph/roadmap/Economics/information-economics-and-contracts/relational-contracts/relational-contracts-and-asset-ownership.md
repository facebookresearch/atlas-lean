# Relational contracts and asset ownership

An upstream and a downstream party and an asset live forever; both are risk neutral and share the interest rate $r > 0$ per period. Each period the upstream party chooses a vector of actions $a$ at cost $c(a)$, with $c(0) = 0$, and uses the asset to produce a good whose value to the downstream party is $Q \in \{Q_L, Q_H\}$ and whose value in an alternative use is $P \in \{P_L, P_H\}$, where $P_L < P_H < Q_L < Q_H$. Given $a$, the two values are independent with $\Pr(Q = Q_H) = q(a)$ and $\Pr(P = P_H) = p(a)$, where $q(0) = p(0) = 0$; write $\Delta Q = Q_H - Q_L$ and $\Delta P = P_H - P_L$. Actions are observed only by the upstream party; $Q$ and $P$ are observed by both parties but cannot be contracted on.

The owner of the asset owns the good. Four *governance structures* combine ownership with the presence or absence of a relational contract.

- *Spot outsourcing* (upstream owns, no relational contract): the parties bargain over the price of the good with equal bargaining power, so the price is $\frac12(Q_i + P_j)$; the upstream party chooses $a^{SO}$ to maximize $\frac12[Q_L + q(a)\Delta Q] + \frac12[P_L + p(a)\Delta P] - c(a)$, and total surplus is $S_{SO} = Q_L + q(a^{SO})\Delta Q - c(a^{SO})$.
- *Spot employment* (downstream owns, no relational contract): the downstream party takes the good without paying, so the upstream party takes no costly action and total surplus is $S_{SE} = Q_L$.
- *Relational employment* (downstream owns): a compensation contract $(s, \{b_{ij}\})$ pays a salary $s$ each period and a bonus $b_{ij}$ when $(Q, P) = (Q_i, P_j)$, $i, j \in \{H, L\}$. The upstream party chooses $a^{RE}$ to maximize $s + \sum_{i,j} b_{ij} \Pr(Q_i, P_j \mid a) - c(a)$, and total surplus is $S_{RE} = Q_L + q(a^{RE})\Delta Q - c(a^{RE})$. Bonuses are honored only if neither party prefers to renege; a party that reneges triggers spot governance forever, under the ownership that is then efficient (with a transfer if the asset is sold).
- *Relational outsourcing* (upstream owns) is defined analogously.

**Theorem.** With trigger strategies as above, for given bonuses $\{b_{ij}\}$ there is a salary $s$ for which the relational-employment contract $(s, \{b_{ij}\})$ is self-enforcing if and only if

$$
\max_{i,j} b_{ij} - \min_{i,j} b_{ij} \ \le\ \frac{1}{r}\bigl(S_{RE} - \max(S_{SE}, S_{SO})\bigr).
$$

The left-hand side is the total temptation to renege (the downstream party's temptation not to pay the largest bonus plus the upstream party's temptation not to pay the smallest); the right-hand side is the present value of the surplus from continuing the relationship over the best spot fallback. The salary only shifts slack between the two parties' reneging constraints.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the source proof uses only the model and its own computations.

## Sources

- G. Baker, R. Gibbons and K. J. Murphy, "Relational contracts and the theory of the firm", *Quarterly Journal of Economics* 117(1) (2002), 39–84, <https://doi.org/10.1162/003355302753399445>: Section II (model, governance structures, (2)–(5)) and Section III.C (constraints (6)–(9) and condition (10), with the sufficiency argument following it). Read in the authors' manuscript marked as forthcoming in the *Quarterly Journal of Economics*.
