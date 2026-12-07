# LSVI-UCB with operation counts

LSVI-UCB as a computation in Cslib's cost monad
`TimeM`, replaying a history $\omega(k, h) = (x^k_h, a^k_h)$ for $K$ episodes, with feature map
$\phi$, rewards $r_h$, $\lambda \in \mathbb{R}$ and bonus multipliers $\beta_k$. It charges one
unit for each addition, subtraction, multiplication, reciprocal, square root and comparison of real
numbers and for each evaluation of $\phi$, and $2d$ for a dot product of vectors of length
$d = |\iota|$ and $2d^2$ for a product of a $d \times d$ matrix with a vector; reading and writing
stored numbers, receiving states and rewards, and bookkeeping are free. Its memory holds, for each
stage $h < H$, a matrix $M_h$ and a weight vector, and one record per past episode, which gives at
each stage $h < H$ the feature vectors of all actions at the state, the action taken and the
reward. It starts with $M_h = \lambda^{-1} I$ (one reciprocal), zero weights and no record. In
episode $k$:

1. for $h = H - 1, \dots, 0$ it computes the weights
   $w_h = M_h \sum_{\tau < k} y_\tau \phi(x^\tau_h, a^\tau_h)$ from the records, with
   $y_\tau = r_h(x^\tau_h, a^\tau_h) + \max_b q_{h+1}(\phi(x^\tau_{h+1}, b))$ for $h < H - 1$
   and $y_\tau = r_h(x^\tau_h, a^\tau_h)$ for $h = H - 1$, where
   $q_h(v) = \min\{w_h^{\mathsf T} v + \beta_k (v^{\mathsf T} M_h v)^{1/2}, H\}$;
2. at each stage $h < H$ it evaluates $\phi$ at the actions at $x^k_h$, chooses the greedy action
   for $q_h$ (the first maximizer in a fixed enumeration of the actions), and replaces $M_h$ by the
   Sherman–Morrison update $M_h - (M_h v)(v^{\mathsf T} M_h) / (1 + v^{\mathsf T} M_h v)$ with
   $v = \phi(x^k_h, a^k_h)$, the feature vector of the action $a^k_h$ that $\omega$ records;
3. it keeps the weights $w_h$ and appends the record of episode $k$.

It returns its memory and the actions it chose. The program replays $\omega$: it takes the states
and the actions from $\omega$, whatever actions it chooses. Lean's conventions apply:
$\lambda^{-1} = 0$ for $\lambda = 0$, the square root of a negative number is $0$, and
$(1 + v^{\mathsf T} M_h v)^{-1} = 0$ when $1 + v^{\mathsf T} M_h v = 0$.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Algorithm 1 and the remark after Theorem 3.1 (storage and the Sherman–Morrison formula).
