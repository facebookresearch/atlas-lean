# Cohesive sets and Morris's contagion characterization

In a finite simple graph $G = (V, E)$ with networked coordination threshold $q \in (0, 1)$, a finite seed set $S \subseteq V$ of $B$-adopters fails to trigger complete contagion under progressive best-response iteration $\bar{h}_q(A) = A \cup \{v : |N(v) \cap A| \ge q \deg(v)\}$ if and only if $V \setminus S$ contains a nonempty strictly $(1 - q)$-cohesive subset.

## Statement

Let $G = (V, E)$ be a finite simple graph with every vertex having positive degree $\deg(v) \ge 1$, and fix a coordination payoff threshold $q \in (0, 1)$. For a subset $C \subseteq V$, call $C$ **strictly $p$-cohesive** ($p \in (0, 1)$) if every vertex $v \in C$ has strictly more than a fraction $p$ of its neighbors inside $C$:

$$
\frac{|N_G(v) \cap C|}{\deg_G(v)} > p \qquad \text{for all } v \in C.
$$

Start progressive best-response dynamics from a finite seed set $S \subseteq V$ by $A_0 = S$ and $A_{t+1} = A_t \cup \{v \in V : |N_G(v) \cap A_t| \ge q \deg_G(v)\}$, with limiting adopter set $A_\infty = \bigcup_{t \ge 0} A_t$. Then:

(**Exact cohesive obstruction.**) The seed set $S$ fails to achieve complete contagion ($A_\infty \ne V$) if and only if $V \setminus S$ contains a nonempty strictly $(1 - q)$-cohesive subset $C$.
## Proof idea

First suppose $C \subseteq V \setminus S$ is nonempty and strictly $(1 - q)$-cohesive. By induction on $t \ge 0$, $A_t \cap C = \varnothing$: at $t = 0$, $S \cap C = \varnothing$; if $A_t \cap C = \varnothing$, then every $v \in C$ satisfies $|N_G(v) \cap A_t| \le \deg_G(v) - |N_G(v) \cap C| < q \deg_G(v)$, so $v \notin A_{t+1}$. Hence $C \subseteq V \setminus A_\infty$, proving $A_\infty \ne V$. Conversely, suppose $C = V \setminus A_\infty \ne \varnothing$. Take any $v \in C$; because $v$ has finite degree and $A_t \uparrow A_\infty$, there is $t$ such that $N_G(v) \cap A_t = N_G(v) \cap A_\infty$. Since $v \notin A_{t+1}$, we have $|N_G(v) \cap A_\infty| < q \deg_G(v)$, equivalently $|N_G(v) \cap C| > (1 - q)\deg_G(v)$, so $C$ is strictly $(1 - q)$-cohesive and contains every other strictly $(1 - q)$-cohesive subset of $V \setminus S$.

## Depends on

- [Networked coordination game and contagion threshold](../../../GameTheory/noncooperative-games/potential-games/network-contagion-and-influence/networked-coordination-game-and-contagion-threshold.md)
- [Monotonicity and termination of irreversible threshold processes](../../../GraphTheory/social-networks/termination-of-threshold-activation-processes.md)

## Proof depends on

- [Networked coordination game and contagion threshold](../../../GameTheory/noncooperative-games/potential-games/network-contagion-and-influence/networked-coordination-game-and-contagion-threshold.md)

## Expansion

Derived here, not stated in the cited sources:

- The characterization holds verbatim for locally finite graphs with finite seed sets.
- Whenever $A_\infty \ne V$, the surviving non-adopter set $V \setminus A_\infty$ is the unique largest strictly $(1 - q)$-cohesive subset of $V \setminus S$.
- Under the opposite tie-breaking rule, where $v$ adopts $B$ only when $|N_G(v) \cap A_t| > q \deg_G(v)$, strict $(1 - q)$-cohesiveness is replaced by weak $(1 - q)$-cohesiveness $|N_G(v) \cap C| \ge (1 - q) \deg_G(v)$.

## Sources

- D. Easley and J. Kleinberg, [*Networks, Crowds, and Markets*](https://doi.org/10.1017/CBO9780511761942), Cambridge University Press, 2010, Chapter 19, Section 19.3 (exact finite-graph progressive threshold characterization).
- S. Morris, ["Contagion"](https://doi.org/10.1111/1467-937X.00121), *The Review of Economic Studies* 67 (2000), no. 1, 57–78 (cohesive-set characterization of networked contagion).
