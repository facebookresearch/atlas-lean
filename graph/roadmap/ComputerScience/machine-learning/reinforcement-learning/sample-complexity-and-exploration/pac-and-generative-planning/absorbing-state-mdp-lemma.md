# Absorbing-state MDP lemma

Making one state $s$ absorbing with per-step reward $(1-\gamma)u$ pins its value at $u$. With $u = V^\star(s)$ the optimal values do not change, and moving $u$ moves all action values by at most $|u - u'|$.

Let $M$ be a discounted MDP with a finite state set and a nonempty finite action set, transition kernel $P_M$, real rewards $r_M$ and discount $0 \le \gamma < 1$. For a state $s$ and a scalar $u \in \mathbb R$, the $s$-absorbing MDP $M_{s,u}$ is identical to $M$ except that $P_{M_{s,u}}(s \mid s, a) = 1$ and $r_{M_{s,u}}(s, a) = (1-\gamma)u$ for every action $a$. Write $V^\pi_{s,u}$, $Q^\pi_{s,u}$, $V^\star_{s,u}$, $Q^\star_{s,u}$ for its values. Every deterministic stationary policy $\pi$ has $V^\pi_{s,u}(s) = u$.

**Lemma.**

1. Let $u^\star = V^\star_M(s)$ and, for a deterministic stationary policy $\pi$, $u^\pi = V^\pi_M(s)$. Then $V^\star_M = V^\star_{s,u^\star}$, and $V^\pi_M = V^\pi_{s,u^\pi}$ for every such $\pi$.
2. For all states $s$, all $u, u' \in \mathbb R$ and all deterministic stationary policies $\pi$,

$$\|Q^\star_{s,u} - Q^\star_{s,u'}\|_\infty \le |u - u'| \quad\text{and}\quad \|Q^\pi_{s,u} - Q^\pi_{s,u'}\|_\infty \le |u - u'|.$$

## Remarks

**The source's claims beyond the statement above.** Agarwal, Kakade and Yang, §2, footnote 2: "We consider the setting where the rewards are in $[0,1]$"; §2: "$\gamma \in (0,1)$ is a discount factor"; Lemma 8: "for all policies $\pi$".

## Sources

- A. Agarwal, S. Kakade and L. F. Yang, "Model-Based Reinforcement Learning with a Generative Model is Minimax Optimal", *Proceedings of the Thirty Third Conference on Learning Theory*, PMLR 125 (2020), 67–83, [proceedings.mlr.press](https://proceedings.mlr.press/v125/agarwal20b.html): Section 4.2 (definition of $M_{s,u}$), Lemma 8 and Lemma 9. The paper allows stochastic stationary policies. The statement above restricts to deterministic stationary policies, but allows arbitrary real rewards and includes $\gamma=0$.
