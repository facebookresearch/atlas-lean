# Kempe–Dobra–Gehrke: push-sum gossip computes averages in O(log n + log 1/ε + log 1/δ) rounds

In the push-sum protocol on n nodes with uniform gossip, after O(log n + log(1/ε) + log(1/δ)) rounds every node's estimate of the average of the nodes' values is, with probability at least 1 − δ, within ε times the average absolute value of the inputs, and it stays so afterwards.

**Theorem (Kempe, Dobra and Gehrke, 2003).** Let $n \ge 2$ nodes $1, \dots, n$ hold values $x_i = a_i/2^B$ with a common denominator exponent $B \ge 0$ and integers $|a_i| < 2^b$ (integer inputs are the case $B = 0$), so that all exchanged quantities are finite binary strings. In the *push-sum* protocol each node $i$ keeps a sum $s_{t,i}$ and a weight $w_{t,i}$, with $s_{0,i} = x_i$ and $w_{0,i} = 1$; at time $0$ it sends the pair $(s_{0,i}, w_{0,i})$ to itself. In every later round $t$, node $i$ sets $s_{t,i}$ and $w_{t,i}$ to the sums of the first and second components of all pairs sent to it in round $t - 1$, chooses a target $f_t(i)$ uniformly at random among all $n$ nodes, independently of all other choices (uniform gossip), and sends the pair $(\tfrac12 s_{t,i}, \tfrac12 w_{t,i})$ both to $f_t(i)$ and to itself (if $f_t(i) = i$, node $i$ receives both halves, that is, its whole pair); its estimate of the average in round $t$ is $s_{t,i} / w_{t,i}$. Then for all $\varepsilon, \delta \in (0, 1)$:

1. There is a deterministic time $t_0 = O(\log n + \log(1/\varepsilon) + \log(1/\delta))$, depending only on $n$, $\varepsilon$ and $\delta$, such that with probability at least $1 - \delta$, for all $t \ge t_0$ and all nodes $i$,

$$
\Big| \frac{s_{t,i}}{w_{t,i}} - \frac1n \sum_j x_j \Big| \le \frac{\varepsilon}{n} \sum_j |x_j| .
$$

When $\sum_j x_j \ne 0$, dividing by $\big|\frac1n \sum_j x_j\big|$ gives relative error at most $\varepsilon \sum_j |x_j| / |\sum_j x_j|$, which is at most $\varepsilon$ whenever all $x_j$ have the same sign; the absolute form also covers $\sum_j x_j = 0$.

2. Every sum $s_{t,i}$ is $\sigma/2^{B+t}$ for an integer $\sigma$ with $|\sigma| \le 2^t \sum_j |a_j| < n 2^{t+b}$, and every weight $w_{t,i}$ is $m/2^t$ for an integer $m$ with $0 < m \le n 2^t$; the halves sent at time $t$ have denominators $2^{B+t+1}$ and $2^{t+1}$. Hence a message sent at time $t$, given by its two integer numerators and the denominator exponents written in binary (values at most $B + t + 1$), has $O(t + b + \log n + \log(B + t + 2))$ bits.

## Expansion

The proof rests on mass conservation: at every time the sums $s_{t,i}$ add up to $\sum_j x_j$ and the weights add up to $n$, and every weight is positive. Writing each node's state as a vector $v_{t,i}$ of contributions from the individual nodes, the potential $\Phi_t = \sum_{i,j} (v_{t,i,j} - w_{t,i}/n)^2$ starts at $\Phi_0 = n(1 - \tfrac1n)^2 + n(n - 1)\tfrac1{n^2} = n - 1$. The time-$0$ step is the deterministic self-send, so the state at time $1$ equals the state at time $0$ and $\Phi_1 = \Phi_0 = n - 1$ (for $n = 2$ both equal $1$). Every later round $t \ge 1$ uses the independent uniform targets $f_t$, and for these rounds $\mathbb{E}[\Phi_{t+1} \mid \text{state at } t] = (\tfrac12 - \tfrac1{4n}) \Phi_t \le \tfrac12\Phi_t$. Hence $\mathbb{E}[\Phi_t] \le (n - 1)2^{-(t-1)} \le n2^{-(t-1)}$ for all $t \ge 1$: the contraction counts completed random gossip rounds, one fewer than the time index. Indeed, for $t \ge 1$ and each node $j$ the column $u = (v_{t,i,j} - w_{t,i}/n)_i$ sums to zero and is updated to $\tfrac12(I + A)u$, where $(Au)_k = \sum_{i : f_t(i) = k} u_i$; independence of the uniform targets gives $\mathbb{E}[u^{\mathsf T}Au] = 0$ and $\mathbb{E}\lVert Au\rVert^2 = (1 - \tfrac1n)\lVert u\rVert^2$. (The source's Lemma 2.3 prints the coefficient $\tfrac12 - \tfrac1{2n}$; with self-calls allowed, two nodes give exactly $\tfrac38$, and only the bound $\le \tfrac12$ is used.) Markov's inequality then makes every contribution vector nearly uniform at a fixed time $t_1 = O(\log n + \log(1/\varepsilon) + \log(1/\delta))$ with probability $1 - \delta/2$ (the *diffusion speed* of uniform gossip). A lower bound on the weights at the same target time is obtained from the trailing $\tau = O(\log n + \log(1/\delta))$ random gossip rounds ending at that time, all taken after the startup send (rounds $t \ge 1$): the node of largest weight at the start of this window has weight at least $1$, and spreading its mass reaches all nodes within the window with probability $1 - \delta/2$ by a push rumor-spreading bound of Frieze and Grimmett, giving every node weight at least $2^{-\tau}$ at the target time. Taking the target time $t_0 = \max\{t_1, \tau + 1\}$ for both estimates, so that the window $[t_0 - \tau, t_0]$ starts at time $1$ or later (the one-round shift does not change the order of $t_0$), Hölder's inequality bounds the error of every ratio $s_{t_0,i}/w_{t_0,i}$ as stated. Persistence for all $t \ge t_0$ is deterministic: every new ratio $s_{t+1,i}/w_{t+1,i}$ is a convex combination, with positive coefficients proportional to the received weights, of ratios at time $t$, and the set of values within $\frac{\varepsilon}{n} \sum_j |x_j|$ of the average is an interval, hence closed under convex combinations; no further probability estimate is needed. Part 2 holds by induction on $t$: each round only halves the transmitted sums and weights, so the denominator exponent grows by at most one per round from $B$ (respectively $0$), while by mass conservation and the triangle inequality $|s_{t,i}| \le \sum_j |x_j|$ and $0 < w_{t,i} \le n$.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous gossip model with independent uniform targets, and the push-sum protocol with its contribution vectors $v_{t,i}$.
- Mass conservation for push-sum and the one-step expectation identity for the potential $\Phi_t$.
- The Frieze–Grimmett bound on the time for push rumor spreading on the complete graph, with an explicit failure probability.
- The quantifier convention: the time $t_0$ is random, and the bound holds simultaneously for all later times $t$.

## Depends on

None.

## Proof depends on

- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Sources

- David Kempe, Alin Dobra and Johannes Gehrke, "Gossip-based computation of aggregate information", Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2003), IEEE (2003), 482–491, [https://doi.org/10.1109/sfcs.2003.1238221](https://doi.org/10.1109/sfcs.2003.1238221) (convergence theorem for Push-Sum; numbered locators on the next bullet).
- David Kempe, Alin Dobra and Johannes Gehrke, "Gossip-based computation of aggregate information", author-hosted copy of the proceedings paper, [https://david-kempe.com/publications/aggregation.pdf](https://david-kempe.com/publications/aggregation.pdf) (Theorem 3.1 for the statement, Theorem 2.1 and Lemma 2.3 for the diffusion speed, Algorithm 1 for the protocol).
