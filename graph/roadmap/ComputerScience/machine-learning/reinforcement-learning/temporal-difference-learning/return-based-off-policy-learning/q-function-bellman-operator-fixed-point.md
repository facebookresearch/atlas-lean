# The action value is the unique fixed point of the Q-function Bellman operator

Let $S$ and $A$ be the finite state and action sets, either of which may be empty, of a Markov
decision process with real rewards $r(x,a)$ and nonnegative transition probabilities
$P(y\mid x,a)$ summing to one over $y$.
Fix a discount $0\le\gamma<1$ and a stochastic policy $\pi$; when $S$ is nonempty and $A$ is empty
there is no stochastic policy, and the statement holds vacuously. Write $V^\pi$ for its state value
and $Q^\pi(x,a)=r(x,a)+\gamma\sum_y P(y\mid x,a)V^\pi(y)$ for its action value.
The state-action transition matrix has entries $P^\pi((x,a),(y,b))=P(y\mid x,a)\pi(b\mid y)$.
The Bellman operator on functions $Q:S\times A\to\mathbb R$ is $T^\pi Q=r+\gamma P^\pi Q$.

1. $T^\pi Q^\pi=Q^\pi$.
2. Every $Q$ satisfying $T^\pi Q=Q$ equals $Q^\pi$.
3. The matrix $I-\gamma P^\pi$ is invertible. The series $\sum_{t=0}^\infty\gamma^t(P^\pi)^t$
   converges absolutely in each entry and has matrix sum $(I-\gamma P^\pi)^{-1}$. Moreover,
   $\sum_{t=0}^\infty\gamma^t(P^\pi)^t r=Q^\pi$.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare consider an agent in a Markov decision process $(\mathcal{X}, \mathcal{A}, \gamma, P, r)$ with a finite state space $\mathcal{X}$, an action space $\mathcal{A}$, a discount factor $\gamma \in [0, 1)$, a transition function $P$ from state–action pairs to distributions over $\mathcal{X}$ and rewards $r$ with values in $[-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$. They take a finite action space to keep the notation simple, and say that Retrace($\lambda$) also handles infinite, possibly continuous, action spaces (Section 1, p. 2 (not read; unverified)). The source states this without proof. In operator notation they write $Q^\pi = \sum_{t \ge 0} \gamma^t (P^\pi)^t r$ (equation (1)), define the Bellman operator of a policy $\pi$ by $\mathcal{T}^\pi Q = r + \gamma P^\pi Q$, and state that its fixed point is $Q^\pi$, so that $\mathcal{T}^\pi Q^\pi = Q^\pi = (I - \gamma P^\pi)^{-1} r$ (Section 1, p. 2 (not read; unverified)).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1 (p. 2), the setting, equation (1) and the sentence after it ($T^\pi Q^\pi = Q^\pi = (I - \gamma P^\pi)^{-1} r$) (not read; unverified).
