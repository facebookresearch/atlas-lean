# Exit from cups in simulated annealing

Let $V$ be a real function on a finite nonempty set $S$, and let $R$ be a transition matrix on $S$ with $R(s, s') > 0$ exactly when $s'$ is a neighbour of $s$. Assume that $(S, V, R)$ is [strongly irreducible](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/strongly-irreducible.md) and [weakly reversible](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/weakly-reversible.md), with [reachability at a height](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/reachable-at.md) along steps of positive $R$-probability. Let $E_0 < E_1 < \dots < E_K$ be the values of $V$, and assume the *continuous increase property*: if $V(s) = E_i$, $V(s') = E_j$ and $j \ge i + 2$, then $R(s, s') = 0$.

A *cup* is a nonempty set $C \subseteq S$ such that, for some real $E$, every $s \in C$ satisfies $C = \{s' : s' \text{ is reachable from } s \text{ at height } E\}$. Let $\underline{V}(C) = \min\{V(s) : s \in C\}$, and let $\overline{V}(C) = \min\{V(s) : s \notin C \text{ and } R(s', s) > 0 \text{ for some } s' \in C\}$. The *bottom* of $C$ is $\{s \in C : V(s) = \underline{V}(C)\}$, its *depth* is $d = \overline{V}(C) - \underline{V}(C)$, with $\min \emptyset = \infty$, so that $d = \infty$ and $e^{-d/T} = 0$ when no state outside $C$ can be reached in one step, and $F$ is the set of states outside $C$ that can be reached in one step from a state of $C$.

Let $T_1 \ge T_2 \ge \dots > 0$ be temperatures. The annealing chain at step $k$, from $X_k = s$, proposes $Y$ with $\Pr[Y = s'] = R(s, s')$, and sets $X_{k+1} = Y$ with probability $\exp(-\max(V(Y) - V(s), 0)/T_k)$ and $X_{k+1} = s$ otherwise. This is the source's indexing; [Hajek's convergence theorem](hajek-s-convergence-theorem-for-simulated-annealing.md) uses $T_{k+1}$ for the step from $X_k$, which is the same chain with the schedule shifted by one.

**Lemma.** For every cup $C$ there is an $\varepsilon > 0$, depending only on $(S, V, R)$ and $C$, such that the following holds for every time $t_0 \ge 1$ (the source writes $t_0 \ge 0$; its temperatures start at $T_1$, so a start at $t_0 = 0$ would need an undefined $T_0$), every $i_0 \in C$, every $j_0 \in F$ and every such temperature schedule, for the chain with $X_{t_0} = i_0$:

**Exponential expulsion rate.** For every integer $r \ge 0$,

$$
\Pr\bigl[X_t \in C \text{ for all } t_0 \le t \le t_0 + r\bigr] \le \frac{1}{\varepsilon} \exp\Bigl(-\varepsilon \sum_{j = t_0}^{t_0 + r} e^{-d/T_j}\Bigr).
$$

**Quasi-uniform exit distribution.** With probability at least $\varepsilon$, the chain either never leaves $C$ after time $t_0$ or its first state outside $C$ is $j_0$.

## Depends on

- [Reachability at a height](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/reachable-at.md)
- [Strong irreducibility](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/strongly-irreducible.md)
- [Weak reversibility](../../machine-learning/bayesian-inference-and-sampling/simulated-annealing-gibbs-stationarity-and-hajek/weakly-reversible.md)

## Remarks

Hajek uses the lemma in his proof of the convergence theorem (cited there as Hajek (1985)) and reduces to the continuous increase property by an embedding argument (p. 425). Under continuous increase one can estimate escape by induction on cup depth (p. 426).

## Sources

- B. Hajek, *Optimization by simulated annealing: a necessary and sufficient condition for convergence*, in *Adaptive Statistical Procedures and Related Topics*, IMS Lecture Notes 8 (1986), 417–427, <https://courses.physics.illinois.edu/ece544na/fa2014/hajek_annealing.pdf>:
  - the model (p. 418): nonincreasing temperature schedules, condition (1), the proposal and the acceptance probability;
  - reachability at height $E$, properties SI and WR (p. 419);
  - cups, $\underline{V}(C)$, $\overline{V}(C)$, the bottom and the depth (p. 421);
  - the continuous increase property (p. 425);
  - the lemma on cups (pp. 425–426): the exponential expulsion rate, part (a), and the quasi-uniform exit distribution, part (b).
- B. Hajek, "Cooling schedules for optimal annealing", *Mathematics of Operations Research* 13(2) (1988), 311–329, doi:[10.1287/moor.13.2.311](https://doi.org/10.1287/moor.13.2.311): the proof, cited in the source above as "Hajek (1985)".
