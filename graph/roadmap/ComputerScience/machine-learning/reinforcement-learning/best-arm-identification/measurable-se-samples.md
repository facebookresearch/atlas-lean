# The sample count of successive elimination is measurable

Let $k \ge 1$, let
$(r_s)_{s \ge 1}$ be real radii and let $t \ge 0$. Equip the histories of $t$ rounds, the
sequences in $(\{0, \dots, k - 1\} \times \mathbb{R})^t$ of the arms played and the rewards
received, with the product of the discrete σ-algebra on the arms and the Borel σ-algebra on
$\mathbb{R}$, and the natural numbers with the discrete σ-algebra. Then the number of samples
drawn by successive elimination with radii $r$ before the phase of round $t + 1$ (`seSamples`),
counted over the earlier phases with at least two arms in play, is a measurable function of the
history of $t$ rounds.

In Lean, the histories are `History k t`, with their product σ-algebra.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 2.1, Definition 1, p. 1082 (the sample complexity bounds the number of time steps until the algorithm terminates); the source does not state measurability, which is proved here. Copy read: the publisher's PDF, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>.
