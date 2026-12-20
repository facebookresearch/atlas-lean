# Kernels of successive elimination

Let $k \ge 1$, let $(r_s)_{s \ge 1}$ be real radii and
let $t \ge 0$. The kernel of successive elimination with radii $r$ at round $t + 1$ is the
deterministic kernel that maps every history $h$ of $t$ rounds to the Dirac measure
$\delta_{a(h)}$ on the arms, where $a(h)$ is the arm chosen by successive elimination with radii
$r$ after $h$ (`seArm`).

In Lean, rounds are counted from `0`, and the kernel is `Kernel.deterministic (seArm r) _`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (a deterministic algorithm); the source does not write its choices as kernels: the Dirac kernels are introduced here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
