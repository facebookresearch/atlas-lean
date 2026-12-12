# Arms of a deterministic run

Let $k$ be a natural number, let $f = (f_t)_{t \ge 0}$ be a
deterministic policy, which plays the arm $f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of
$t$ rounds, let $x$ be real reward stacks and let $H_n$ be the history of $n$ rounds that $f$
produces on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and receives the entry
$x_{N_a(H_t), a}$ of the stack of arm $a$, where $N_a(h)$ is the number of rounds of $h$ in which
arm $a$ is played. Then for every $n$ and every $u < n$, the arm played in round $u + 1$ of $H_n$
is $f_u(H_u)$, the choice of $f$ after the first $u$ rounds.

In Lean, round $u + 1$ is the coordinate `u : Fin n` of the history.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, p. 1082 (states that an algorithm samples at each time step $t$ an arm $a_t$, and that its selection may depend on the history, the actions and rewards up to time $t - 1$); here the selection in round $u + 1$ is the deterministic function $f_u$ of the history of the first $u$ rounds. The publisher's copy, the version read: <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
