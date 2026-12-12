# Run of HOO with random tie-breaking

Let $(P_{h,i})$ be a tree of coverings of a
measurable space $\mathcal X$, let $\nu_1$ and $\rho$ be real numbers, let $\kappa_t$ be point
kernels for HOO, and let $\nu$ be a Markov kernel from $\mathcal X$ to $[0, 1]$, giving noisy
evaluations. For $n \ge 0$, let $Z_{t,(h,i)}$ be independent fair coins with values in
$\{0, 1\}$, one for each round $1 \le t \le n$ and each node $(h, i)$ of depth $h < n$. The run of
HOO with random tie-breaking over $n$ rounds is the joint law of the coins and of the history
$(X_1, Y_1, \dots, X_n, Y_n)$ such that, given the coins, the history follows the interaction of
the noisy evaluations with HOO with parameters $\nu_1$ and $\rho$, the point kernels $\kappa_t$,
and, in each round $t$, the tie-breaking rule that chooses, at a tie at a node $(h, i)$, the child
$(h + 1, 2i - Z_{t,(h,i)})$.

The definition takes any real $\nu_1$ and $\rho$. For $\nu_1 > 0$ and $0 < \rho < 1$, the parameters
of the source's Algorithm 1 ("Parameters: Two real numbers $\nu_1 > 0$ and $\rho \in (0, 1)$",
p. 1662), it is the run of Algorithm 1, which draws "$Z \sim \mathrm{Ber}(0.5)$" at each tie ("e.g.,
choose a child at random") and moves to $(h + 1, 2i - Z)$ (lines 10–11, p. 1662), with its coins
drawn in advance. In round $t$, HOO goes down from the root and each move increases the depth by
one, so it meets each node at most once, and its ties at distinct nodes use distinct coins. The
coins of round $t$ are independent of the coins, the points and the rewards of the earlier rounds.
Round $t$ meets ties only at nodes of $\mathcal T_{t-1}$, of depth at most $t - 1$, as each round
plays a node of depth at most its number (`fst_hooNode_le`), so the coins cover every tie of the
first $n$ rounds; the coins at the other nodes are not used. So, given the earlier rounds, the node
of each round has the law it has in Algorithm 1, and the history, with the coins used at its ties,
has the law of the run of Algorithm 1.

In Lean, the coins are `c : Coins n = Fin n → (h : Fin n) → Fin (2 ^ h) → Fin 2`, the coin of
round `t + 1` at the node `(h, i)` being `c t h i`, with rounds and indices counted from `0` (the
source's node `(h, i)` is the node `(h, i - 1)` of `Node 2`). Their law is `coinLaw n`, the uniform
probability measure on `Coins n`; the tie-breaking rules are `coinRule c : ℕ → Node 2 → Fin 2`,
with `coinRule c t a = (c t a.1 a.2).rev` for `t < n` and `a.1 < n`, so that the coin `1` chooses
the child `Node.child _ 0`, the source's $(h + 1, 2i - 1)$, and the coin `0` the child
`Node.child _ 1`, the source's $(h + 1, 2i)$; and `coinRun T ν₁ ρ κ ν n` is the
probability measure `coinLaw n ⊗ₘ coinKernel T ν₁ ρ κ ν n` on `Coins n × History X n`, where the
kernel maps `c` to `interaction ν (hooStrategy T ν₁ ρ (coinRule c) κ) n`.
