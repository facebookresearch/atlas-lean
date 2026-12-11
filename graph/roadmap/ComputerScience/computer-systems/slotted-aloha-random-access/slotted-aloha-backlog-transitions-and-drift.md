# Slotted Aloha backlog transitions and drift

With finitely many unbuffered nodes, slotted Aloha's backlog is a Markov chain that can drop by at most one per slot; its success probability and drift are explicit binomial expressions.

**Lemma.** In the idealized slotted multiaccess model with $m$ nodes and no buffering (6a), run slotted Aloha with retransmission probability $q_r$. Let $n \in \{0, \dots, m\}$ be the number of backlogged nodes at the start of a slot and $q_a = 1 - e^{-\lambda/m}$, the probability that an unbacklogged node received at least one packet during the previous slot and so transmits. Put

$$Q_a(i, n) = \binom{m-n}{i}(1-q_a)^{m-n-i} q_a^{\,i}, \qquad Q_r(i, n) = \binom{n}{i}(1-q_r)^{n-i} q_r^{\,i},$$

the probabilities that exactly $i$ unbacklogged, respectively backlogged, nodes transmit. Then the backlog $n$ evolves as a Markov chain with transition probabilities

$$P_{n, n+i} = \begin{cases} Q_a(i,n), & 2 \le i \le m-n,\\ Q_a(1,n)\,[1 - Q_r(0,n)], & i = 1,\\ Q_a(1,n)\,Q_r(0,n) + Q_a(0,n)\,[1 - Q_r(1,n)], & i = 0,\\ Q_a(0,n)\,Q_r(1,n), & i = -1, \end{cases}$$

and $0$ otherwise. The probability of a successful slot in state $n$ is

$$P_{\mathrm{succ}}(n) = Q_a(1,n)\,Q_r(0,n) + Q_a(0,n)\,Q_r(1,n) = (m-n)q_a(1-q_a)^{m-n-1}(1-q_r)^n + (1-q_a)^{m-n}\,n q_r(1-q_r)^{n-1},$$

and the drift, the expected change of backlog in one slot from state $n$, is

$$D_n = (m-n)\,q_a - P_{\mathrm{succ}}(n).$$

With the attempt rate $G(n) = (m-n)q_a + n q_r$, for small $q_a$ and $q_r$ one has the approximations $P_{\mathrm{succ}}(n) \approx G(n)e^{-G(n)}$ and $\Pr[\text{idle}] \approx e^{-G(n)}$, from $(1-x)^y \approx e^{-xy}$.

*Example.* With $n = 0$ the state rises by $i \ge 2$ exactly when $i$ new packets collide, and stays at $0$ when at most one node transmits.

*Boundaries.* The lemma is exact for the finite unbuffered model; the Poisson form $G e^{-G}$ is an approximation. For large $m$ the chain has a desired stable point and an undesired one with backlog near $m$, and under the infinite-node assumption (6b) the backlog drifts to infinity once it passes the unstable equilibrium, so ordinary slotted Aloha has no steady state there.

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)

## Proof depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)

## Expansion

(1) Given backlog $n$, the $n$ backlogged nodes transmit independently with probability $q_r$, giving $Q_r(\cdot, n)$; each of the $m-n$ other nodes transmits iff its Poisson($\lambda/m$) arrival count in the previous slot is positive, independently, with probability $q_a = 1 - e^{-\lambda/m}$, giving $Q_a(\cdot, n)$; the two groups are independent. (2) Every new packet that is transmitted and not successful joins the backlog, and the backlog falls by one exactly when a backlogged packet succeeds. (3) A slot is a success iff exactly one node transmits: one new and no backlogged, or no new and one backlogged; this gives $P_{\mathrm{succ}}$, and expanding the binomial terms gives the closed form. (4) Case analysis on the number $i$ of new transmissions: $i \ge 2$ means a collision and $+i$; $i = 1$ gives $+1$ if some backlogged node also sends and $0$ if none does (the new packet succeeds); $i = 0$ gives $-1$ if exactly one backlogged node sends and $0$ otherwise. These cases sum to 1. (5) The expected number of new packets that enter the backlog accounting is $(m-n)q_a$, the expected departures are $P_{\mathrm{succ}}(n)$, so $D_n = (m-n)q_a - P_{\mathrm{succ}}(n)$. (6) The next state depends only on $n$ and the fresh slot's independent randomness, which is the Markov property.

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Chapter 4 ("Multiaccess Communication"); chapter text published by the first author at [source text](https://web.mit.edu/dimitrib/www/datanets.html), Section 4.2.2 (pp. 278–281): Eqs. (4.1)–(4.3) for $Q_a$, $Q_r$ and the transition probabilities, Fig. 4.3, the drift $D_n$ and success probability (4.4)–(4.5), the attempt rate $G(n)$ and the approximation (4.6); Fig. 4.4 and the following discussion of the two stable points and of the infinite-node case.
