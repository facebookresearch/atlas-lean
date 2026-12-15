# Increasingly greedy sequence of policies

Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$ and real transition values $P(x' \mid x, a)$, which need
not be nonnegative or sum to $1$. A sequence $(\pi_k)_{k \ge 0}$ of stochastic policies is
increasingly greedy with respect to a sequence $(Q_k)_{k \ge 0}$ of Q-functions
$Q_k : S \times A \to \mathbb{R}$ when, for every $k \ge 0$ and every pair $(x, a)$,
$(P^{\pi_{k+1}} Q_{k+1})(x, a) \ge (P^{\pi_k} Q_{k+1})(x, a)$, where
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$
is the product of the matrix $P^\pi$ on state–action pairs (`stateActionKernel`) and the vector
$Q$.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare write: "Many natural sequences of policies are increasingly greedy, including $\varepsilon_k$-greedy policies (with non-increasing $\varepsilon_k$) and softmax policies (with non-increasing temperature). See proofs in the appendix." (Section 3.2, p. 5). In Appendix B they write: "It is obvious to see that this property holds if all policies $\pi_k$ are greedy w.r.t. $Q_k$. Indeed in such case, $\mathcal{T}^{\pi_{k+1}} Q_{k+1} = \mathcal{T} Q_{k+1} \ge \mathcal{T}^\pi Q_{k+1}$ for any $\pi$." and "Of course not all policies satisfy this property (a counter-example being $\pi_k(a|x) := \arg\min_{a'} Q_k(x, a')$)." (p. 10). The source states the second of these without proof. They state: "Lemma 3. Let $(\beta_k)$ be a non-decreasing sequence of soft-max parameters. Then the sequence of policies $(\pi_k)$ which are soft-max (with parameter $\beta_k$) w.r.t. the sequence of functions $(Q_k)$ is increasingly greedy w.r.t. that sequence." (p. 10). The source's proof of Lemma 3 (p. 11), to which Section 3.2 refers for soft-max policies, compares with the soft-max policy of $\beta_k Q_{k+1}$, which is $\pi_k$ only when $\beta_k \bigl(Q_{k+1}(y, b) - Q_k(y, b)\bigr)$ is the same for every action $b$ at every state $y$.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 3.2, Definition 1 (p. 5); Appendix B, Definition 2, Lemma 3 and its proof (pp. 10–11).
