# The rejection-chains algorithm for coalitions

Fix a [college-admissions market](../college-admissions-with-responsive-preferences-and-dropping-strategies.md) with true lists and quotas $(P, q)$, let $\mu$ be the outcome of the [student-optimal stable mechanism](../the-student-optimal-stable-mechanism.md), let $\bar C$ be a [coalition](coalitions-of-colleges-and-joint-manipulation.md), and choose $B^1_c \subseteq \mu(c)$ for each $c \in \bar C$. The *rejection-chains algorithm for coalitions* with input $(B^1_c)_{c \in \bar C}$ starts from $\mu$ and the applications made while running the SOSM. At the start, each member $c$ rejects every student of $B^1_c$. The algorithm then treats the members one at a time:

1. While some member has not been treated, pick one, $c$, and set $i = 0$; when all are treated, stop.
2. Increase $i$ by one. If $B^i_c = \varnothing$, return to step 1. Otherwise let $s$ be the $P_c$-least student of $B^i_c$, set $B^{i+1}_c = B^i_c \setminus \{s\}$, and run *round $i$* exactly as in [the single-college algorithm](../the-rejection-chains-algorithm.md), except that it stops as soon as $s$ or a later rejected student would next apply to a member of $\bar C$: the algorithm then *returns to* $\bar C$.

If it stops in step 1, the algorithm *does not return to* $\bar C$. For a random market, $\pi_{\bar C}$ is the probability that the algorithm returns to $\bar C$ for some input with at least one $B^1_c$ nonempty.

## Depends on

- [Coalitions of colleges and joint manipulation](coalitions-of-colleges-and-joint-manipulation.md)
- [The rejection-chains algorithm](../the-rejection-chains-algorithm.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix B.5.1, Algorithm 4 (rejection chains with coalitions), and Appendix B.5.2, the definition of $\pi$ for coalitions; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
