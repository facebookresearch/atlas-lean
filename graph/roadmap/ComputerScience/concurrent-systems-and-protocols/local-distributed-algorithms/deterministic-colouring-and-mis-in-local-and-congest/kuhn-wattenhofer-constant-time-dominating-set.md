# Kuhn–Wattenhofer dominating set approximation in $O(k^2)$ rounds

For every integer k ≥ 1, a randomized synchronous distributed algorithm that approximately solves the fractional dominating set linear program and then rounds it computes, in O(k²) rounds with O(log(Δ+2) + log(k+1))-bit messages, a dominating set of expected size at most (1 + α ln(Δ+1)) times the minimum, with α = k((Δ+1)^{1/k} + (Δ+1)^{2/k}).

**Theorem (Kuhn and Wattenhofer, 2005).** Let $G = (V, E)$ be a finite simple graph with $n \ge 1$ nodes $v_1, \dots, v_n$ and maximum degree $\Delta$. For a node $v_i$ let $N_i$ be its closed neighbourhood ($v_i$ together with its neighbours), $\delta_i$ its degree, $\delta^{(1)}_i$ the largest degree of a node in $N_i$, and $\delta^{(2)}_i$ the largest degree of a node at distance at most $2$ from $v_i$. A set $S \subseteq V$ is a dominating set if $S \cap N_i \ne \emptyset$ for every $i$, and $\mathrm{DS}_{\mathrm{OPT}}$ denotes a minimum dominating set. The fractional dominating set problem $\mathrm{LP}_{\mathrm{MDS}}$ is to minimize $\sum_{i=1}^n x_i$ subject to $\sum_{j \in N_i} x_j \ge 1$ for all $i$ and $x \ge 0$; a feasible $x$ is an $\alpha$-approximation if $\sum_i x_i \le \alpha \sum_i x^*_i$ for an optimal solution $x^*$. The parameter $k \ge 1$ is an integer known to all nodes. Communication is synchronous: in every round each node may send one message to each of its neighbours. The rounding algorithm of item 1 never transmits fractional values: given its own real $x_i$, a node communicates only degrees and one-bit join announcements, so its messages have $O(\log(\Delta + 2))$ bits. The fractional algorithms of items 2 and 3 (Algorithms 2 and 3 of the source) do send their current values $x_i$ to their neighbours, which test whether $\sum_{j \in N_i} x_j \ge 1$ to become covered, besides colors, numbers of active or uncovered neighbours and degrees. Their values have finite representations: in Algorithm 2 every $x_i$ is $0$ or $(\Delta + 1)^{-m/k}$ with an integer $0 \le m < k$, sent as the exponent $m$, and in Algorithm 3 every $x_i$ is $0$ or $a^{-m/(m+1)}$ for integers $1 \le a \le \Delta + 1$ and $0 \le m < k$, sent as the pair $(a, m)$; the receiving node evaluates the covering test exactly from these integers. Hence all messages have $O(\log(\Delta + 2) + \log(k + 1))$ bits. Nodes use no identifiers in the algorithms and need not know $n$. Then:

1. (Rounding, Theorem 3.) There is a randomized distributed algorithm that runs in a constant number of rounds and turns any $\alpha$-approximation $x$ of $\mathrm{LP}_{\mathrm{MDS}}$, each node $v_i$ being given its own value $x_i \ge 0$ (an arbitrary real), into a dominating set $\mathrm{DS}$ with $\mathbb{E}[|\mathrm{DS}|] \le (1 + \alpha \ln(\Delta + 1))\,|\mathrm{DS}_{\mathrm{OPT}}|$.

2. (Fractional solution, $\Delta$ known, Theorem 4.) If every node knows $\Delta$, a deterministic distributed algorithm computes a $k(\Delta + 1)^{2/k}$-approximation of $\mathrm{LP}_{\mathrm{MDS}}$ and terminates after $2k^2$ rounds.

3. (Fractional solution, $\Delta$ unknown, Theorem 5.) Without knowledge of $\Delta$, a deterministic distributed algorithm computes a feasible solution of $\mathrm{LP}_{\mathrm{MDS}}$ with approximation ratio $k\bigl((\Delta + 1)^{1/k} + (\Delta + 1)^{2/k}\bigr)$ and terminates after $4k^2 + O(k)$ rounds.

4. (Combination, Theorem 6.) Running the algorithm of item 3 followed by the rounding of item 1 yields, in $4k^2 + O(k)$ rounds, a dominating set $\mathrm{DS}$ with $\mathbb{E}[|\mathrm{DS}|] \le \bigl(1 + k\bigl((\Delta + 1)^{1/k} + (\Delta + 1)^{2/k}\bigr) \ln(\Delta + 1)\bigr)\,|\mathrm{DS}_{\mathrm{OPT}}|$. For $\Delta \ge 2$ this factor is $O(k\Delta^{2/k}\log \Delta)$; the exact form also covers $\Delta \le 1$, where the factor is at least $1$ (for $\Delta = 0$ every node is isolated and the algorithm returns $V$, which is optimal; for $\Delta = 1$ the factor is $1 + k(2^{1/k} + 2^{2/k}) \ln 2$).

In particular, for constant $k$ the algorithm runs in a constant number of rounds.

## Expansion

The rounding algorithm lets each node $v_i$ compute $\delta^{(2)}_i$ in two rounds, join the dominating set with probability $p_i = \min\{1, x_i \ln(\delta^{(2)}_i + 1)\}$, computed locally from its own value $x_i$ (only degrees and join announcements are communicated), and then join deterministically if no node of $N_i$ has joined. The expected number of nodes of the first kind is at most $\alpha \ln(\Delta + 1)\,|\mathrm{DS}_{\mathrm{OPT}}|$ because $\sum_i x^*_i \le |\mathrm{DS}_{\mathrm{OPT}}|$, and the probability that $N_i$ receives no node is bounded by the means inequality and $(1 - x/m)^m \le e^{-x}$; summing the two contributions with the help of Lemma 1, $\sum_i 1/(\delta^{(1)}_i + 1) \le |\mathrm{DS}|$ for every dominating set $\mathrm{DS}$, gives Theorem 3. For Lemma 1, assign each node $v_i$ to one dominator $d(i) \in \mathrm{DS} \cap N_i$; then $\delta^{(1)}_i \ge \deg d(i)$, and a dominator $d$ is assigned at most $\deg d + 1$ nodes, so $\sum_i 1/(\delta^{(1)}_i + 1) \le \sum_i 1/(\deg d(i) + 1) \le |\mathrm{DS}|$. (The node's own degree would not do: in a star with nine leaves the center alone dominates, but $\sum_i 1/(\delta_i + 1) = 9/2 + 1/10 > 1$.)

The fractional algorithms run an outer loop over $\ell = k - 1, \dots, 0$ and an inner loop over $m = k - 1, \dots, 0$. A node whose number of still uncovered ("white") neighbours is large relative to $(\Delta + 1)^{\ell/k}$ raises $x_i$ to $(\Delta + 1)^{-m/k}$, and the increase is charged equally to dual-like variables $z_j$ of the white nodes it covers. Lemmas 3 and 4 (and Lemmas 6 and 7 for the version without $\Delta$) bound the number of active nodes per neighbourhood by $(\Delta + 1)^{(m+1)/k}$ and the charge per node, and comparing $\sum_i z_i$ with the LP dual gives the approximation ratios.

Key unstated prerequisites needed before this node is ready for formalization:

- The integer program and the linear relaxation $\mathrm{LP}_{\mathrm{MDS}}$ of minimum dominating set, its dual, and weak duality, in the form $\sum_i x^*_i \le |\mathrm{DS}_{\mathrm{OPT}}|$ and the dual lower bound used for the charging argument.
- A synchronous round model with probabilistic local choices, so that the expectation in Theorem 3 is over the nodes' independent random bits.
- Lemma 1 (every dominating set has size at least $\sum_i 1/(\delta^{(1)}_i + 1)$) and the elementary inequalities of Facts 1 and 2.
- The invariants of the nested loops (Lemmas 2–4 and 5–7) that bound the number of active nodes and the charges.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Sources

- Fabian Kuhn and Roger Wattenhofer, "Constant-time distributed dominating set approximation", *Distributed Computing* 17(4), 2005, 303–310, [https://doi.org/10.1007/s00446-004-0112-5](https://doi.org/10.1007/s00446-004-0112-5) (Section 3 for the model; Theorem 3 and Algorithm 1; Theorem 4 and Algorithm 2; Theorem 5 and Algorithm 3; Theorem 6).
