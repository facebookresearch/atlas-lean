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

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare write: "We consider an agent interacting with a Markov Decision Process $(\mathcal{X}, \mathcal{A}, \gamma, P, r)$. $\mathcal{X}$ is a finite state space, $\mathcal{A}$ the action space, $\gamma \in [0, 1)$ the discount factor, $P$ the transition function mapping state-action pairs $(x, a) \in \mathcal{X} \times \mathcal{A}$ to distributions over $\mathcal{X}$, and $r : \mathcal{X} \times \mathcal{A} \to [-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$ is the reward function. For notational simplicity we will consider a finite action space, but the case of infinite – possibly continuous – action space can be handled by the Retrace($\lambda$) algorithm as well." (Section 1, p. 2). The source states this without proof. They also write: "Using operator notation, we write this as $Q^\pi := \sum_{t \ge 0} \gamma^t (P^\pi)^t r$. (1) The Bellman operator $\mathcal{T}^\pi$ for a policy $\pi$ is defined as $\mathcal{T}^\pi Q := r + \gamma P^\pi Q$ and its fixed point is $Q^\pi$, i.e. $\mathcal{T}^\pi Q^\pi = Q^\pi = (I - \gamma P^\pi)^{-1} r$." (Section 1, equation (1) and the sentence after it, p. 2).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1 (p. 2), the setting, equation (1) and the sentence after it ($T^\pi Q^\pi = Q^\pi = (I - \gamma P^\pi)^{-1} r$).
