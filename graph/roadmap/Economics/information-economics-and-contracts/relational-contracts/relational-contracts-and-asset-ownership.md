# Relational contracts and asset ownership

An upstream and a downstream party, with common interest rate $r > 0$ per period, trade a good that the upstream party produces each period with an asset. The upstream party's actions $a$ cost $c(a)$. An outcome has labels $i, j \in \{H, L\}$, with value $Q_i$ to the downstream party and value $P_j$ in an alternative use, and its weight $w_{ij}(a)$ is the product of $q(a)$ for $i = H$ or $1 - q(a)$ for $i = L$ and of $p(a)$ for $j = H$ or $1 - p(a)$ for $j = L$. The values $Q_L, Q_H, P_L, P_H$, the real functions $c$, $q$, $p$ and the actions are arbitrary. Write $\Delta Q = Q_H - Q_L$ and $\Delta P = P_H - P_L$. Three *governance structures* give the parties these payoffs and this total surplus:

- *Spot outsourcing* (the upstream party owns the asset), with the actions $a^{SO}$: the price of the good is $\frac12(Q_i + P_j)$, so the upstream party gets $U_{SO} = \frac12[Q_L + q\Delta Q] + \frac12[P_L + p\Delta P] - c$ and the downstream party $D_{SO} = \frac12[Q_L + q\Delta Q] - \frac12[P_L + p\Delta P]$, with $q$, $p$ and $c$ at $a^{SO}$, and the surplus is $S_{SO} = Q_L + q(a^{SO})\Delta Q - c(a^{SO})$.
- *Spot employment* (the downstream party owns the asset): the upstream party gets $U_{SE} = 0$, the downstream party $D_{SE} = Q_L$, and the surplus is $S_{SE} = Q_L$.
- *Relational employment* (the downstream party owns the asset): a contract $(s, \{b_{ij}\})$ pays the salary $s$ each period and the bonus $b_{ij}$ on the outcome labelled $(i, j)$. With the actions $a^{RE}$ the upstream party gets $U_{RE} = s + \sum_{i,j} b_{ij}\, w_{ij}(a^{RE}) - c(a^{RE})$, the downstream party $D_{RE} = Q_L + q(a^{RE})\Delta Q - (U_{RE} + c(a^{RE}))$, and the surplus is $S_{RE} = Q_L + q(a^{RE})\Delta Q - c(a^{RE})$.

With trigger strategies, a party that reneges triggers spot governance forever, under an ownership that is then efficient. If the downstream party keeps the asset ($S_{SO} \le S_{SE}$), the contract is *self-enforcing* when $-b_{ij} + D_{RE}/r \ge D_{SE}/r$ and $b_{ij} + U_{RE}/r \ge U_{SE}/r$ for all $i, j$; if it sells the asset to the upstream party at a price $\pi$ ($S_{SE} \le S_{SO}$), when $-b_{ij} + D_{RE}/r \ge D_{SO}/r + \pi$ and $b_{ij} + U_{RE}/r \ge U_{SO}/r - \pi$ for all $i, j$. When the two spot surpluses agree, either fallback ownership is permitted.

**Theorem.** For given bonuses $\{b_{ij}\}$, actions $a^{SO}$ and $a^{RE}$, efficient fallback ownership and price $\pi$, there is a salary $s$ for which the relational-employment contract $(s, \{b_{ij}\})$ is self-enforcing if and only if

$$
\max_{i,j} b_{ij} - \min_{i,j} b_{ij} \ \le\ \frac{1}{r}\bigl(S_{RE} - \max(S_{SE}, S_{SO})\bigr).
$$

## Sources

- G. Baker, R. Gibbons and K. J. Murphy, "Relational contracts and the theory of the firm", *Quarterly Journal of Economics* 117(1) (2002), 39–84, <https://doi.org/10.1162/003355302753399445>: Section II (the model) and Sections III.A–C (governance structures, (2)–(5), constraints (6)–(9), and condition (10) with the sufficiency argument following it). Locators follow the authors' manuscript marked as forthcoming in the *Quarterly Journal of Economics* and dated June 2001. The source takes $P_L < P_H < Q_L < Q_H$, so that the values determine the labels and the bonus is paid when $(Q, P) = (Q_i, P_j)$, actions a vector with $c(0) = q(0) = p(0) = 0$, $q$ and $p$ probabilities, and $a^{SO}$ and $a^{RE}$ the upstream party's optimal actions under spot outsourcing and under the contract, and treats the strict cases $S_{SE} > S_{SO}$ (the asset is kept) and $S_{SO} > S_{SE}$ (it is sold); the statement above holds without these assumptions, and also when $S_{SE} = S_{SO}$, with either ownership.
