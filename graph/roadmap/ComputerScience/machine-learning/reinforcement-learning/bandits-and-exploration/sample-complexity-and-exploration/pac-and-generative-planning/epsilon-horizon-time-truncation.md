# Epsilon-horizon time truncation

Let $M$ be a stochastic Markov decision process with
finitely many states and actions whose reward at each state $i$ is $R(i)$ whatever the action, with
$0 \le R(i) \le R_{\max}$; let $0 \le \gamma < 1$ and $\varepsilon > 0$, and let $\pi$ be any
history-dependent randomized policy, which may be restricted to given sets of available actions at
each state. For a state $i$ and $T \in \mathbb{N}$ let $V^\pi(i, T)$ be the $T$-step discounted
return of $\pi$ from $i$: the expectation of $R(i_1) + \gamma R(i_2) + \dots + \gamma^{T-1} R(i_T)$
over the paths $i_1 = i, i_2, i_3, \dots$ of $\pi$ started at $i$, which is $0$ for $T = 0$. Then,
with no condition on $T$, for every state $i$ the limit $V^\pi(i) = \lim_{T \to \infty} V^\pi(i, T)$
exists and is the discounted value $\sum_{t \ge 0} \gamma^t \, \mathbb{E}[R(i_{t+1})]$ of $\pi$ from
$i$. Moreover, for every $T \in \mathbb{N}$ such that $R_{\max} \le \varepsilon(1-\gamma)$ or

$$T \ge \frac{1}{1-\gamma}\,\log\frac{R_{\max}}{\varepsilon(1-\gamma)},$$

the $\varepsilon$-horizon time with $\log$ the natural logarithm, every state $i$ satisfies

$$V^\pi(i, T) \le V^\pi(i) \le V^\pi(i, T) + \varepsilon.$$

With no states, both conclusions hold vacuously.

## Sources

- [M. Kearns and S. Singh, *Near-Optimal Reinforcement Learning in Polynomial Time* (Section 4, Lemma 2 and its proof, equations (9)–(14), pp. 215–216)](<https://www.cis.upenn.edu/~mkearns/papers/KearnsSinghE3.pdf>), for any policy of their model, whose policies map states to actions (Definition 2, p. 212) and whose payoffs are random, attached to states, with means $R(i)$ between $0$ and $R_{\max}$ through which the returns are defined (Definitions 1 and 4, pp. 211–212); the rewards here are those means. The source defines $V^\pi(i)$ as the limit of the $T$-step returns (p. 213); that this limit exists is derived here. For $R_{\max} = 0$ the source's logarithm is undefined; that case, and the statement for history-dependent randomized policies, restricted to available actions or not, are derived here.
