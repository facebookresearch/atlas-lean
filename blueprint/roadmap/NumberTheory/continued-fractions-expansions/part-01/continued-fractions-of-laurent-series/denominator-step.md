# Successive Laurent convergent denominators

Let $K$ be a field and let
$\alpha \in K((x^{-1}))$ be irrational, with partial quotients $b_0, b_1, \dots$ and convergents
$P_n / Q_n$, using the notation of Chaichana, Chitmung, and Laohakosol (INTEGERS 26, Article A57):
$P_{-1} = 1$, $Q_{-1} = 0$, $P_0 = b_0$, $Q_0 = 1$.
Let $v$ be the Laurent series order. For each $n \ge 0$, $Q_n \ne 0$, $Q_{n+1} \ne 0$,
$v(Q_{n+1}) < v(Q_n)$, and $v(Q_{n+1}) = v(b_{n+1}) + v(Q_n)$. In Lean,
$Q_n$ is `laurentConvDen α (n + 1)` and $b_{n+1}$ is `laurentPartialQuotient α (n + 1)`.
