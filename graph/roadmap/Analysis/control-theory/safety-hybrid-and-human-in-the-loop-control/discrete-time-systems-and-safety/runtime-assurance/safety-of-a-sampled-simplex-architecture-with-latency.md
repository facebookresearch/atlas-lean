# Safety of a sampled simplex architecture with latency

Consider a set $X$ of states with a function $d : X \times X \to \mathbb{R}$, the distance, of which no property is assumed, and a plant whose state $x(t) \in X$ evolves in continuous time under either a primary or a backup controller, a safe set $\mathrm{Safe}$, and a set $R \subseteq \mathrm{Safe}$. The backup controller is in effect at the times in a set $B \subseteq \mathbb{R}$ and the primary controller at the other times. From the first decision time $t_0$ on, $x$ follows the controller in effect: for $t_0 \le a \le b$, $x$ is a trajectory of the plant on $[a, b]$ under the primary controller and some admissible disturbance if no time in the open interval $(a, b)$ is in $B$, and under the backup controller and some admissible disturbance if every time in $(a, b)$ is in $B$ (so both hold when $a = b$). Assume:

1. **robust backup invariance:** every trajectory under the backup controller that starts in $R$ stays in $R$ for all later times, for every admissible disturbance;
2. **sound lookahead:** at each decision time $t_k$ the monitor computes, from an estimate $\hat x_k$ with $d(x(t_k), \hat x_k) \le \varepsilon$, a set $Q_k$ containing every state reachable in time $[0, \delta]$ from any state within $\varepsilon$ of $\hat x_k$ under the primary controller and every admissible disturbance;
3. **timing:** the decision times $t_0 < t_1 < \cdots$ satisfy $t_k \to \infty$ as $k \to \infty$, consecutive decision times satisfy $t_{k+1} - t_k \le h_{\max}$, a switch decided at $t_k$ takes effect within $\ell_{\max} \ge 0$ (some time in $[t_k, t_k + \ell_{\max}]$ is in $B$), and $\delta \ge h_{\max} + \ell_{\max}$;
4. **decision rule:** the primary controller is kept at $t_k$ only if $Q_k \subseteq R$, and switching is latched: if $a \in B$ and $a \ge t_0$, then every time $s \ge a$ is in $B$. Nothing else relates the decisions to keep the primary controller and the set $B$; in particular the backup controller may take effect without a decided switch.

If the primary controller is kept at the first decision time $t_0$, or $t_0 \in B$ and $x(t_0) \in R$, then $x(t) \in \mathrm{Safe}$ for all $t \ge t_0$.

## Proof sketch

**Proof.** Because $t_k \to \infty$, the intervals $[t_k, t_{k+1}]$ cover $[t_0, \infty)$. While the primary controller is kept, suppose it was kept at $t_k$, so $Q_k \subseteq R$. Until the next decision takes effect, at most $h_{\max} + \ell_{\max} \le \delta$ after $t_k$, the primary controller drives the state from $x(t_k)$, which is within $\varepsilon$ of $\hat x_k$, so by soundness the state stays in $Q_k \subseteq R$. If the decision at $t_{k+1}$ keeps the primary controller, the argument repeats. If it engages the backup, the switch takes effect at a time $s \le t_{k+1} + \ell_{\max} \le t_k + \delta$, when the state is still in $Q_k \subseteq R$; from then on robust backup invariance keeps it in $R$. In every case the state stays in $R \subseteq \mathrm{Safe}$.

- Runtime safety shield (simplex) over discrete dynamics: the discrete-time form of the same invariance argument
- A sampled safety margin with bounded drift certifies safety over a latency window: the margin form of the lookahead test over the latency window

## Sources

- K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, "Runtime assurance for safety-critical systems: an introduction to safety filtering approaches for complex control systems", *IEEE Control Systems Magazine* 43(2), 2023, <https://arxiv.org/abs/2110.03506>, "The Simplex Architecture" (plant, primary controller, backup controller, boundary monitor and decision logic, pp. 27–28), latched implementations (pp. 20–21), and the implicit simplex filter, which uses an overapproximation of the reachable set and a robustly forward invariant backup set in the nondeterministic case (pp. 34–35). The continuous-time composition with sampling and latency is proved on the page.
