# Von Neumann's minimax theorem from coupled multiplicative-weights self-play

Let $M : I \times J \to \mathbb{R}$ with $I, J$ finite and nonempty, $\Delta(I)$, $\Delta(J)$ the probability simplices, $N = \max(|I|, |J|)$, and $D = \max M - \min M$. For $T \ge 1$ rounds, the row player plays $p_t \in \Delta(I)$ and the column player plays $q_t \in \Delta(J)$, each by multiplicative weights with the capped rate $\eta = \min\{\sqrt{\ln n/T}, 1/2\}$ ($n = |I|$, respectively $|J|$), where in round $t$ the row player's loss for $i$ is $(\sum_j q_t(j) M(i,j) - \min M)/D$ and the column player's loss for $j$ is $(\max M - \sum_i p_t(i) M(i,j))/D$ (all losses $0$ if $D = 0$). Then the average strategies $\bar p = \frac1T \sum_{t<T} p_t$ and $\bar q = \frac1T \sum_{t<T} q_t$ satisfy

$$
\max_{j \in J} \sum_i \bar p(i) M(i,j) - \min_{i \in I} \sum_j \bar q(j) M(i,j) \le 4D\sqrt{\frac{\ln N}{T}}.
$$

Moreover [von Neumann's minimax theorem](../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md) holds for $M$: some $q^\star \in \Delta(J)$ maximizes $\min_{i \in I} \sum_j q(j) M(i,j)$, some $p^\star \in \Delta(I)$ minimizes $\max_{j \in J} \sum_i p(i) M(i,j)$, the two optima are equal, and $\bar p$, $\bar q$ are optimal up to $\varepsilon = 4D\sqrt{\ln N/T}$: $\max_j \sum_i \bar p(i) M(i,j) \le \max_j \sum_i p^\star(i) M(i,j) + \varepsilon$ and $\min_i \sum_j \bar q(j) M(i,j) \ge \min_i \sum_j q^\star(j) M(i,j) - \varepsilon$.

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4: Section 4.3, Theorem 4.6 (regret), and Section 4.4 (minimax from external regret).
- Yoav Freund and Robert E. Schapire, "Adaptive Game Playing Using Multiplicative Weights", Games and Economic Behavior 29 (1999), 79–103, Section 5 (minimax using exponential weights against a best response). The finite-horizon bound for two players both using multiplicative weights is derived here.
