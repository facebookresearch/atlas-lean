# Policy existence reduces to optimal observability

Let $M[\mathit{obs}]$ be a POMDP, with $M = (S, I, G, \mathit{Act}, P, \mathit{rew})$ and $\mathit{obs} : S \to O \cup \{o_G\}$ as for the [minimal expected reward](minimal-expected-reward-of-a-pomdp.md), with rational transition probabilities and rewards, such that $I$, $O$, $\mathit{Act}$ and $G$ are nonempty and every observation in $O$ is the observation of some state, and let $\tau \in \mathbb{Q}_{\ge 0}$. Let $M' = (S', I', G, \mathit{Act}', P', \mathit{rew}')$ be the MDP with

- states $S' = S \cup S_O \cup \{s_\infty, s_\tau\}$, where $S_O = \{s_o \mid o \in O\}$ consists of a new state for each observation and $s_\infty$ and $s_\tau$ are two further new states;
- initial states $I' = I \cup S_O$ and the same goal states $G$;
- actions $\mathit{Act}' = \{\alpha_o \mid \alpha \in \mathit{Act},\ o \in O\}$, a copy of each action tagged with each observation;
- transitions $P'(s, \alpha_o) = P(s, \alpha)$ if $s \in S \setminus G$ and $\mathit{obs}(s) = o$, or if $s \in G$; $P'(s_o, \alpha_o)$ uniform on $S_O \cup \{s_\tau\}$; $P'(s_\tau, \alpha_o)$ uniform on $G$; and $P'(s, \alpha_o)$ the point mass on $s_\infty$ in every other case;
- rewards $\mathit{rew}'(s) = \mathit{rew}(s)$ for $s \in S$, $\mathit{rew}'(s) = 0$ for $s \in S_O$, $\mathit{rew}'(s_\infty) = 1$ and $\mathit{rew}'(s_\tau) = \tau$.

Then $M'$ is computable in polynomial time from the joint encoding of $M[\mathit{obs}]$ and the rational threshold $\tau$, and $\mathrm{MinExpRew}(M[\mathit{obs}]) \le \tau$ holds if and only if there is an observation function $\mathit{obs}' : S' \to O' \cup \{o_G\}$ with $|O'| \le |O|$ such that $\mathrm{MinExpRew}(M'[\mathit{obs}']) \le \tau$.

## Depends on

- [Minimal expected reward of a POMDP](minimal-expected-reward-of-a-pomdp.md)

## Proof depends on

None.

The two extreme cases are decided before applying this construction. If every state is a goal the reward before the first goal is zero. If there is no goal the expected reward is infinite.

## Sources

- Alyzia-Maria Konsta, Alberto Lluch Lafuente and Christoph Matheja, "What Should Be Observed for Optimal Reward in POMDPs?", Computer Aided Verification (CAV 2024), Lecture Notes in Computer Science, pp. 373–394, 2024, <https://doi.org/10.1007/978-3-031-65633-0_17>; read in arXiv:2405.10768v2, <https://arxiv.org/abs/2405.10768v2>: Section 3.2, proof of Theorem 1 and Figure 4 (the construction of $M'$, its polynomial-time computability and the equivalence), with the correctness proof in Appendix A.1.
