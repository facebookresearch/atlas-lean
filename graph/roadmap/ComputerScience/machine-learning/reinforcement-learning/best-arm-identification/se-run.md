# Run of successive elimination on reward stacks

Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be
real radii and let $x = (x_{m,i})_{m \ge 0,\ 0 \le i \le k - 1}$ be real reward stacks,
$x_{m,i}$ being the reward of the $(m + 1)$-th play of arm $i$. For $n \ge 0$, the value is the
history of the first $n$ rounds in which each round plays the arm chosen by successive elimination
with radii $r$ (`seArm`) after the history of the earlier rounds, and receives the first entry of
that arm's stack not received in an earlier round.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, p. 1082 (sampling arm $a$ at a time step yields a reward drawn from the law of $R(a)$) and Section 3.1, Algorithm 3, p. 1086 (the samples of successive elimination); the source does not state the run on fixed sequences of rewards. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
- A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362. The source indexes an arm’s rewards by its own pull count. The same convention is used here with a successive-elimination rule rather than the KL-UCB policy. <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>
