# Consensus and the long-horizon limit

Consider the source's dynamic beauty contest: a continuum of agents $i \in [0, 1]$ with best responses

$$a_{i,t} = \Theta_t + \gamma E_{i,t}[a_{i,t+1}] + \alpha E_{i,t}[a_{t+1}],\qquad \alpha, \gamma > 0,$$

where $a_t$ is the average action and $E_{i,t}$ agent $i$'s rational expectation; fix $T \ge 2$, let $\Theta_t = 0$ for $t \ne T$ and $\Theta_T$ be random with mean $0$, and impose $\lim_{k\to\infty}\gamma^kE_{i,t}[a_{t+k}] = 0$.

**Definition 1.** Information is *complete* if $E_{i,t}[\Theta_T] = E_{j,t}[\Theta_T]$ with probability $1$ for all $i \ne j$ and $t \le T - 1$, and *incomplete* otherwise.

**Definition 2.** Agents *reach a consensus* about the future trajectory if $E_{i,t}[a_\tau] = E_{j,t}[a_\tau]$ with probability $1$ for all $i \ne j$ and $t < \tau \le T$.

**Proposition 2.** Along any rational expectations equilibrium, lack of consensus about future outcomes is possible only when information is incomplete.

**Proposition 4 (limit).** Under the source's Assumption 1 (no learning before $T$) and incomplete information, let $\phi_T$ and $\phi^*_T = \delta^T$ be the incomplete- and complete-information
slopes of [higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md), with $\bar E^h$ the order-$h$ average expectation. If $\lim_{h\to\infty}\operatorname{var}(\bar E^h[\Theta_T]) = 0$, then
$\phi_T/\phi^*_T \to 0$ as $T \to \infty$.

*Planned proof.* For Proposition 2 the source argues that, under rational expectations, the information sets pin down the beliefs of all endogenous
outcomes, so a common belief about the fundamental yields a common belief about the outcomes. For Proposition 4 it shows, in an online appendix that
is not held, that $\phi_T/\phi^*_T$ converges to $\lim_{h\to\infty}\beta_h$, with $\beta_h$ as on the linked page, and that this limit is $0$ under the variance condition. The proofs remain to be
written.

The source's discussion of when the variance condition holds is not stated here.

## Depends on

- [Higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section IV.A–B, equations (11)–(12), Definitions 1–2, Proposition 2 and footnote 7 (pp.2489–2492), and Section IV.D, Proposition 4 and the paragraph after it (pp.2497–2498).
