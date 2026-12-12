# Trajectory

For parameters with maximum effort $u_{\max}$, an incentive $f$, a horizon $T$ and an initial
state $q_0$: an effort $u \colon \mathbb R \to \mathbb R$ and a path $q = (S, I, x)$ such that
$u$ is measurable with $u(t) \in [0, u_{\max}]$ for $t \in [0, T]$; $q$ is continuous on
$[0, T]$ with $S(t) \ge 0$, $I(t) \ge 0$, $S(t) + I(t) \le 1$ and $0 < x(t) < 1$ for
$t \in [0, T]$; and, writing $F$ for the right-hand side of the controlled outbreak and imitation
dynamics, $t \mapsto F(q(t), u(t))$ is integrable on $[0, T]$ and
$q(t) = q_0 + \int_0^t F(q(s), u(s))\,ds$ for $t \in [0, T]$.
