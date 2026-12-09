# The college reporting game and approximate equilibrium

Fix a [random market](random-markets-and-regular-sequences.md) $\tilde\Gamma = (C, S, \succ_C, k, \mathcal D)$. Each college $c$ has an additive utility $u_c$ on sets of students:

$$u_c(S') = \sum_{s \in S'} u_c(s) \text{ if } |S'| \le q_c, \qquad u_c(S') < 0 \text{ otherwise},$$

where $u_c(s) = u_c(\{s\})$, $s \mathrel{P_c} s'$ exactly when $u_c(s) > u_c(s')$, $u_c(s) > 0$ for acceptable students and $u_c(s) < 0$ for unacceptable ones. Along a sequence of random markets the utilities are bounded: $\sup u_c(s) < \infty$, the supremum taken over all $n$, $s \in S^n$ and $c \in C^n$.

In the *reporting game*, the players are the colleges. Each one simultaneously submits a list and quota $(P'_c, q'_c)$. Then the students' lists are drawn as in the random market and reported truthfully, and the outcome is the [student-optimal stable mechanism](the-student-optimal-stable-mechanism.md) $\varphi$ applied to the reports. College preferences and the distribution of student lists are common knowledge; the realized student lists are not known when colleges report.

For $\varepsilon > 0$, a report profile $(P^*_C, q^*_C)$ is an *$\varepsilon$-Nash equilibrium* if no college $c$ and report $(P'_c, q'_c)$ satisfy

$$\mathbb E\bigl[u_c\bigl(\varphi((P_S, P'_c, P^*_{C - c}), (q'_c, q^*_{-c}))(c)\bigr)\bigr] > \mathbb E\bigl[u_c\bigl(\varphi((P_S, P^*_C), q^*)(c)\bigr)\bigr] + \varepsilon,$$

where $P_S$ is the random profile of student lists and the expectations are over it. *Truth-telling* is the profile in which every college reports its true list and quota.

## Depends on

- [Random markets and regular sequences](random-markets-and-regular-sequences.md)
- [The student-optimal stable mechanism](the-student-optimal-stable-mechanism.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section III, the additive utilities, the normal-form game and the definition of an ε-Nash equilibrium; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
