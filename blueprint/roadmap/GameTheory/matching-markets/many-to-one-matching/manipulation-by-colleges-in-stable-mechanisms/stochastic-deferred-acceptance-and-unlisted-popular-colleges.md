# Stochastic deferred acceptance and unlisted popular colleges

Fix a market $\tilde\Gamma^n$ of a [regular sequence of random markets](random-markets-and-regular-sequences.md), with distribution $\mathcal D^n = (p^n_c)$ and list length $k$. Index the colleges $1, \dots, n$ in order of decreasing popularity, so that $c' \le c$ implies $p^n_{c'} \ge p^n_c$, and order the students in a fixed way.

*Stochastic deferred acceptance* draws students' lists only as they are used. Each student $s$ starts with $A_s = \varnothing$, and the students enter one at a time. An entering or rejected student $s$ with $|A_s| < k$ draws colleges from $\mathcal D^n$ until one $c \notin A_s$ appears, adds it to $A_s$ and applies to it. If $|A_s| \ge k$, she stops. A college that has no vacancy and prefers each of its students to $s$ rejects her, and she continues. Otherwise it accepts her: if it was full, it rejects its least preferred student, who continues; if it had a vacancy, the next student enters. Call its result $\mu$.

*Stochastic rejection chains* with input $B^1_c \subseteq \mu(c)$ run the [rejection-chains algorithm](the-rejection-chains-algorithm.md) from $\mu$, keeping the drawn lists and the sets $A_s$. A rejected student with $|A_s| < k$ draws her next college from $\mathcal D^n$, avoiding $A_s$, and the algorithm *returns to* $c$ if $c$ is drawn.

At the end of stochastic deferred acceptance, let

$$V_c = \{c' \le c : c' \notin A_s \text{ for every student } s\}, \qquad Y_c = |V_c|,$$

the colleges at least as popular as $c$ that appear on no student's list so far. Let $\pi_c$ be the probability that the rejection-chains algorithm returns to $c$ for some input $B^1_c \subseteq \mu(c)$. For $B^1_c \subseteq \mu(c)$, let $\pi^{B^1_c}_c$ be the probability that the stochastic rejection chains with input $B^1_c$ return to $c$, given $\mu$ and $Y_c > \mathbb E[Y_c]/2$. Finally, let $c^*(n) = 16\bar q n k / \ln(\bar q n)$.

## Depends on

- [Random markets and regular sequences](random-markets-and-regular-sequences.md)
- [The rejection-chains algorithm](the-rejection-chains-algorithm.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Appendix B.1.3, Algorithms 2 and 3 and the definitions of the popularity order, $\pi_c$, $V_c$, $Y_c$, $\pi^{B^1_c}_c$ and $c^*(n)$; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
