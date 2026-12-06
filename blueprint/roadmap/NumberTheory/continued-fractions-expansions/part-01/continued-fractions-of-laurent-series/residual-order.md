# Order of a Laurent convergent residual

Let $K$ be a field and let
$\alpha \in K((x^{-1}))$ be irrational, with partial quotients $b_0, b_1, \dots$ and convergents
$P_n / Q_n$, using the notation of Chaichana, Chitmung, and Laohakosol (INTEGERS 26, Article A57):
$P_{-1} = 1$, $Q_{-1} = 0$, $P_0 = b_0$, $Q_0 = 1$.
Let $v$ be the Laurent series order. For each $n \ge -1$, $Q_n \alpha - P_n \ne 0$ and
$v(Q_n \alpha - P_n) = -v(Q_{n+1})$. At $n=-1$ this reads $v(-1)=0=-v(Q_0)$.
The residual at Lean index `k` is `laurentConvDen α k * α - laurentConvNum α k`, corresponding
to $n=k-1$ in their notation.
