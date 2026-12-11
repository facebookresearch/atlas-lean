# Running time and memory of LSVI-UCB

Count operations in Cslib's cost monad `TimeM`: one
unit for each addition, subtraction, multiplication, reciprocal, square root and comparison of real
numbers and for each evaluation of the feature map; reading and writing stored numbers, receiving
states and rewards, and bookkeeping are free, and vector operations cost their scalar operations
($2d$ for a dot product of vectors of length $d$, $2d^2$ for a product of a $d \times d$ matrix and
a vector). Let $d = |\iota|$ be the dimension of the features, $n = |A| \ge 1$ the number of
actions, $H$ the horizon, $\lambda \in \mathbb{R}$, $(\beta_k)_k$ bonus multipliers, $\omega$ a
history, $\omega(k, h) = (x^k_h, a^k_h)$, and $K$ a number of episodes, and replay $\omega$ for $K$
episodes with LSVI-UCB with Sherman–Morrison updates of its matrices, started at $\lambda^{-1} I$
(`runT`), whose memory holds $H$ matrices of size $d \times d$, $H$ weight vectors and one record
per episode.

1. The run performs $1 + \sum_{k < K} \sum_{h < H} c(k, h)$ operations, where
   $c(k, h) = k (t_h + 2d) + 2d^2 + n + n e + (n - 1) + u$ is the cost of step $h$ of episode $k$:
   stage $h$ of the backward sweep, with $k$ regression targets of cost
   $t_h = n e + (n - 1) + 1$ each for $h < H - 1$ (the maxima over the actions of the values of
   stage $h + 1$) and $t_{H-1} = 1$, their weighted sum and one matrix-vector product; then the $n$
   evaluations of the feature map at the current state, the $n$ evaluations of the optimistic
   value, of cost $e = 2d^2 + 4d + 4$ each, the $n - 1$ comparisons of the greedy choice and the
   Sherman–Morrison update, of cost $u = 6d^2 + 3d + 2$.
2. If $d \ge 1$, each step costs $c(k, h) \le 25 d^2 n (k + 1)$, so at most $25 d^2 n K$ in the
   episodes $k < K$, and the run costs at most $1 + 25 d^2 n K T$ operations, with $T = KH$ steps.
   The bounds do not involve the states.
3. After $K$ episodes its matrix of stage $h < H$ is the iterate of the recursive least-squares
   (Sherman–Morrison) updates from $\lambda^{-1} I$. If $\lambda > 0$, then this matrix equals
   $(\Lambda^K_h)^{-1}$, for $K \ge 1$ the weights in the memory are those of episode $K - 1$, at
   stage $h < H$ of episode $k < K$ the run chooses the greedy action (`greedy`, the first
   maximizer in a fixed enumeration of the actions) for $Q^k_h$ at $x^k_h$, and a history whose
   actions are the ones it chooses is a run of LSVI-UCB.
4. After $K$ episodes its memory holds $K$ records, which give, at the stages $h < H$ of the
   episodes $\tau < K$, the feature vectors $\phi(x^\tau_h, b)$ of all actions $b$, the actions
   $a^\tau_h$ and the rewards $r_h(x^\tau_h, a^\tau_h)$. Counting one cell per stored real number
   and per stored action ($d^2$ for each of the $H$ matrices, $d$ for each of the $H$ weight
   vectors and $H (n d + 2)$ for each record), the memory takes $H d^2 + H d + K H (n d + 2)$
   cells, at most $3 (d^2 H + d n T)$ if $d \ge 1$.
5. For all initial states $x^k_0 = \mathrm{init}(k)$ and transitions
   $x^k_{h+1} = \mathrm{env}(k, h, x^k_h, a^k_h)$ there is a run of LSVI-UCB (`run`), and for
   $\lambda > 0$ the program chooses its actions.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, the remark after Theorem 3.1: the algorithm stores $\Lambda_h$, $w_h$, the rewards and $\{\phi(x^k_h, a)\}_{a \in A}$, in $O(d^2 H + d A T)$ space, and with the Sherman–Morrison formula takes $O(d^2 A K)$ time per step, $O(d^2 A K T)$ in total.
