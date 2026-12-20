# Successive elimination

Let $k \ge 1$ and let $(r_s)_{s \ge 1}$ be real radii.
Successive elimination with radii $r$ is the policy $\pi = (\pi_t)_{t \ge 1}$ of the
$k$-armed bandit, with arms $0, \dots, k - 1$, for which $\pi_t$ maps a history $h$ of $t - 1$
rounds to the probability measure on the arms that puts mass $1$ on the arm chosen by successive
elimination with radii $r$ after $h$ (`seArm`).

In Lean, a policy is a `Policy k`, and rounds are counted from `0`: the kernel
`(sePolicy r).kernel t` maps a history `h` of `t` rounds to the point mass at `seArm r h`, and it
is the text's $\pi_{t+1}$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, p. 1082 (an algorithm chooses the arm of time step $t$ from the actions and rewards up to time $t - 1$) and Section 3.1, Algorithm 3, p. 1086 (states successive elimination as an algorithm that stops when one arm is left, with the radii $\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$); the source does not write it as a policy over all rounds: that form, with the replay of the last arm after the stop, is introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
