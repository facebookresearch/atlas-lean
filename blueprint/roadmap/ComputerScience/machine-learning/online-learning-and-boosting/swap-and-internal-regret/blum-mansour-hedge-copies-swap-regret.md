# Blum-Mansour with Hedge copies: swap regret $\eta T + N\ln N/\eta$ and $2\sqrt{T N \ln N}$

Let $X$ be a finite nonempty set of $N \ge 1$ actions, $T \ge 0$ a horizon and $\ell_0, \dots, \ell_{T-1} \in [-1,1]^X$
losses. Run $N$ copies of Hedge with rate $\eta$, one copy $j$ for each action, each starting from unit weights: copy $j$
keeps weights $w_t^j(a)$, with $w_0^j(a) = 1$ and $w_{t+1}^j(a) = w_t^j(a) \exp(-\eta\, p_t(j)\, \ell_t(a))$, and in round
$t$ proposes the distribution $q_t(j, a) = w_t^j(a) / \sum_b w_t^j(b)$. In round $t$ the learner plays a stationary
distribution $p_t$ of the row-stochastic matrix $q_t$ ($p_t = p_t q_t$), and copy $j$ is charged the scaled losses
$p_t(j)\,\ell_t$. Then:

- for every rate $0 < \eta \le 1$, every such sequence of plays $(p_t)_{t<T}$ and every map $\delta : X \to X$,

    $$\sum_{t<T} \langle p_t, \ell_t\rangle \le \sum_{t<T} \sum_i p_t(i)\,\ell_t(\delta(i)) + \eta T + \frac{N \ln N}{\eta};$$

- for $N \ge 2$ and $T \ge N \ln N$, with the rate $\eta = \sqrt{N \ln N / T}$, every such sequence of plays has swap
  regret at most $2\sqrt{T N \ln N}$;
- for every rate $\eta$, such sequences of plays exist.

The bounds hold whichever stationary distribution the learner chooses in each round.

## Proof sketch

By the Blum-Mansour decomposition the swap regret is at most the sum of the copies' external regrets on their scaled
losses. The scaled losses may be negative, but $\eta \le 1$ gives $\lvert \eta\, p_t(j)\, \ell_t(a) \rvert \le 1$, and
$e^y \le 1 + y + y^2$ for $\lvert y \rvert \le 1$ gives copy $j$ a second-order Hedge bound: its external regret is at most
$\eta$ times the sum over the rounds of the second moments of its scaled losses in its own weighting, plus $\ln N/\eta$.
These second moments are at most $p_t(j)$, so summing over $j$ gives $\eta T + N\ln N/\eta$; with
$\eta = \sqrt{N \ln N / T}$ both terms equal $\sqrt{T N \ln N}$, and $T \ge N \ln N$ gives $\eta \le 1$. The copies'
proposals in round $t$ depend only on the earlier rounds, and every row-stochastic matrix has a stationary distribution,
so a sequence of plays can be chosen round after round.

## Sources

- Avrim Blum and Yishay Mansour, "From External to Internal Regret", Journal of Machine Learning Research 8, 2007, Section 3: the reduction ($N$ copies of an external-regret algorithm, the stationary distribution $p = pQ$ of their proposals, copy $i$ charged $p_i\,\ell_t$), Theorem 5 (the swap regret is at most the sum of the copies' external regrets; its argument uses no bound on the losses, which the paper takes in $[0, 1]$) and Corollary 7 (swap regret $O(\sqrt{T N \log N})$ with optimized experts algorithms as the copies).
- Elad Hazan, *Introduction to Online Convex Optimization*, arXiv:1909.05207 (versions 1 to 3), Section 1.3.3, Algorithm 1 and Theorem 1.5: Hedge from unit weights satisfies $\sum_t x_t^\top \ell_t \le \sum_t \ell_t(i^\star) + \varepsilon \sum_t x_t^\top \ell_t^2 + \log N / \varepsilon$ for nonnegative losses. Its proof, with $e^y \le 1 + y + y^2$ for $\lvert y \rvert \le 1$ in place of $e^{-x} \le 1 - x + x^2$ for $x \ge 0$, gives the same bound for the copies' signed scaled losses, as $\eta\, \lvert p_t(j)\, \ell_t(a) \rvert \le 1$; with second moments at most $p_t(j)$, summing over the $N$ copies gives $\eta T + N \ln N/\eta$, and the rate $\eta = \sqrt{N \ln N / T}$ gives $2\sqrt{T N \ln N}$.
- Tim Roughgarden, "CS364A: Algorithmic Game Theory", Stanford University, 2013: Lecture #18, "From External Regret to Swap Regret and the Minimax Theorem", Theorem 2.1 and its proof (the reduction run with $n$ instantiations of the multiplicative weights algorithm), <https://theory.stanford.edu/~tim/f13/l/l18.pdf>; Lecture #17, "No-Regret Dynamics", Section 2.2, step 1 of the multiplicative weights algorithm ($w_1(a) = 1$ for every action $a$), <https://theory.stanford.edu/~tim/f13/l/l17.pdf>.
