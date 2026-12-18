# Simulation lemma for T-step returns with payoff errors

For $0<\varepsilon\le R_{\max}$ and the models below, if every payoff mean and every transition probability of a model $\hat M$ is within $c\,(\varepsilon/(N T G))^2$ of those of an MDP $M$, then every $T$-step policy has $T$-step returns within $\varepsilon$ in $M$ and $\hat M$, for the average return ($G = R_{\max}$) and for the discounted return ($G = T R_{\max}$).

**Lemma.** Let $R_{\max} > 0$. There is a constant $c > 0$, depending only on $R_{\max}$, such that the following holds. Let $M$, $\hat M$ be two Markov decision processes sharing the states $1, \dots, N$ and the actions $a_1, \dots, a_k$, with transition probabilities $P^a_M(ij)$ and $P^a_{\hat M}(ij)$ (nonnegative, summing to $1$ over $j$) and payoffs attached to states with means $R_M(i) \in [0, R_{\max}]$ and $R_{\hat M}(i) \in \mathbb{R}$. For $\alpha \ge 0$, say that $\hat M$ approximates $M$ within $\alpha$ (the source's $\alpha$-approximation) when

$$|R_{\hat M}(i) - R_M(i)| \le \alpha \quad\text{and}\quad |P^a_{\hat M}(ij) - P^a_M(ij)| \le \alpha \qquad \text{for all states } i, j \text{ and actions } a.$$

Let $T \ge 1$, $0 < \varepsilon \le R_{\max}$ and $0 \le \gamma < 1$. A $T$-step policy $\pi = (\pi_1, \dots, \pi_T)$ is a sequence of maps from states to actions, $\pi_t$ giving the action at step $t$. For a model $L$ among $M$ and $\hat M$, a $T$-path $p = (i_1, \dots, i_{T+1})$ has probability $\Pr^\pi_L[p] = \prod_{t=1}^{T} P^{\pi_t(i_t)}_L(i_t i_{t+1})$ under $\pi$, and the $T$-step returns of $\pi$ from a state $i$ are

$$U^\pi_L(i, T) = \sum_p \Pr^\pi_L[p]\, \frac{1}{T} \sum_{t=1}^{T} R_L(i_t), \qquad V^\pi_L(i, T) = \sum_p \Pr^\pi_L[p] \sum_{t=1}^{T} \gamma^{t-1} R_L(i_t),$$

summing over the $T$-paths with $i_1 = i$. Then:

1. *(Average return.)* If $\hat M$ approximates $M$ within $c\,(\varepsilon/(N T R_{\max}))^2$, then $|U^\pi_{\hat M}(i, T) - U^\pi_M(i, T)| \le \varepsilon$ for every $T$-step policy $\pi$ and every state $i$.
2. *(Discounted return.)* If $\hat M$ approximates $M$ within $c\,(\varepsilon/(N T^2 R_{\max}))^2$, then $|V^\pi_{\hat M}(i, T) - V^\pi_M(i, T)| \le \varepsilon$ for every $T$-step policy $\pi$ and every state $i$.

Stationary policies are the $T$-step policies with $\pi_1 = \dots = \pi_T$.

## Remarks

The source's claims beyond the statement above. Lemma 4 (pp. 219–221) asks for an $O((\varepsilon/(N T G^T_{\max}))^2)$-approximation, where $G^T_{\max}$ is the largest possible $T$-step return, at most $R_{\max}$ for average returns and at most $T R_{\max}$ for discounted returns (Section 2, p. 213). It states the average-return case only for the policies of $\Pi^{T,\varepsilon/2}_M$ (ergodic, with $\varepsilon/2$-return mixing time $\le T$), and the discounted case, for $T$ at least the $\varepsilon$-horizon time, as a bound on the infinite-horizon discounted returns of any policy, obtained by combining the $T$-step bound with Lemma 2. The source states the passage to infinite horizons without a detailed proof.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [T-step discounted return of a policy in a Markov decision process](../../truncated-discounted-value.md)

## Proof depends on

None.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, doi:10.1023/A:1017984413808: Definition 7 and Lemma 4 (Simulation Lemma) with its proof, equations (15)–(31) (Section 5.2, pp. 219–221), and the definition of $G^T_{\max}$ (Section 2, p. 213).
