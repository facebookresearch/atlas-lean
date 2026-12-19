# Differential privacy under continual observation

Dwork, Naor, Pitassi and Rothblum showed that a running count over a stream of bits can be released at every step with event-level differential privacy and polylogarithmic error, and that error logarithmic in the stream length is unavoidable.

**Theorem (Dwork–Naor–Pitassi–Rothblum, 2010).** Let $T \ge 2$ be an integer and $\varepsilon > 0$. A continual counter receives a stream $x_1, \dots, x_T \in \{0,1\}$, one bit per time step, and after receiving $x_t$ outputs an estimate $\hat c_t$ of $c_t = \sum_{i \le t} x_i$; it is $\varepsilon$-differentially private (event level) if the joint distribution of $(\hat c_1, \dots, \hat c_T)$ changes by a factor at most $e^{\varepsilon}$ on every event when one bit of the stream is changed. (a) Upper bound: there is an $\varepsilon$-differentially private continual counter such that for every stream, every fixed $t \le T$ and every $\beta \in (0,1)$, $\Pr[\lvert \hat c_t - c_t \rvert > C \varepsilon^{-1} (\log T)^{3/2} \log(1/\beta)] \le \beta$ for an absolute constant $C$; by a union bound over the $T$ times, all estimates are simultaneously within $O(\varepsilon^{-1} (\log T)^{3/2} \log(T/\beta))$ with probability at least $1 - \beta$. (b) Lower bound: there are absolute constants $c > 0$ and $T_0$ such that for every $T \ge T_0$, every $\varepsilon$ with $T^{-1/2} \le \varepsilon \le 1$ and every $\varepsilon$-differentially private continual counter, there is a stream with $\Pr[\max_{t \le T} \lvert \hat c_t - c_t \rvert \ge c\, \varepsilon^{-1} \log T] > 1/2$; that is, simultaneous accuracy $o(\varepsilon^{-1} \log T)$ with probability at least $1/2$ on every stream is impossible in this regime. (Some lower limit on $\varepsilon$ is needed: the counter that always outputs $0$ is perfectly private with error at most $T$, so no bound exceeding $T$ can hold.)

## Expansion

For (a), let $L = \lceil \log_2 T \rceil$ and arrange the time steps as leaves of a complete binary tree of depth $L$. Each node, root and leaves included, stores the sum of the bits in its subtree plus independent Laplace noise of scale $(L+1)/\varepsilon$. This is $\varepsilon$-differentially private, because each bit lies in exactly $L + 1$ subtrees (the nodes on the path from its leaf to the root), so changing one bit changes the vector of node sums by at most $L + 1$ in $\ell_1$. The prefix sum at time $t$ is the sum of at most $L + 1$ node values from the dyadic decomposition of $[1, t]$, and a tail bound for sums of at most $L + 1$ independent Laplace variables of scale $(L+1)/\varepsilon$ gives the stated error.

For (b), let $k = \lfloor \ln T/(4\varepsilon) \rfloor$. Since $\varepsilon \le 1$ and $T \ge T_0$, $k \ge 1$; since $\varepsilon \ge T^{-1/2}$, $k \le \sqrt T \ln T/4 \le T/4$, so there are $B = \lfloor T/k \rfloor \ge 4$ disjoint blocks of length $k$. For $0 \le j < B$, let $s^{(j)}$ be the stream equal to $1$ exactly at positions $jk + 1, \dots, jk + k$. Let $F_j$ be the event that the first time $t$ with $\hat c_t \ge k/2$ lies in block $j$; these events are disjoint. Suppose all estimates were within $k/2$ with probability at least $1/2$ on every stream. Then $\Pr[F_j \mid s^{(j)}] \ge 1/2$, and since $s^{(j)}$ differs from the all-zero stream in $k$ positions, group privacy gives $\Pr[F_j \mid 0] \ge e^{-\varepsilon k}/2 \ge T^{-1/4}/2$. Summing over the disjoint events yields $B\, T^{-1/4}/2 \le 1$. However $B \ge T/(2k) \ge 2\varepsilon T/\ln T \ge 2\sqrt T/\ln T > 2 T^{1/4}$ for $T \ge T_0$, a contradiction. The error level $k/2$ is at least $c\,\varepsilon^{-1}\log T$ for a suitable $c$, and it is at most $T$ in this regime.

Key unstated prerequisites needed before this node is ready for formalization:

- Event-level differential privacy for streams and group privacy for $k$ changed positions.
- The binary-tree (dyadic decomposition) mechanism with all $L + 1$ nodes per bit, and tail bounds for sums of Laplace variables.
- The packing lower bound over block streams in the stated range of $\varepsilon$.

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Differential privacy](../../differential-privacy/differentially-private.md)

## Sources

- C. Dwork, M. Naor, T. Pitassi and G. N. Rothblum, "Differential privacy under continual observation", Proc. 42nd ACM STOC (2010), 715–724, [https://doi.org/10.1145/1806689.1806787](https://doi.org/10.1145/1806689.1806787) (the binary counting mechanism with its error theorem and the logarithmic lower bound; pan-private variants are not part of this statement).
