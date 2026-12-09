# Triangular-array central limit theorem for a nonlinear cluster estimating equation

Let rows
of $n$ clusters contribute $\psi_{n,i}(\beta)$ on a probability space, where at the truth the scores
$\psi_{n,i}(\beta_0)$ are independent within rows, measurable, mean zero and bounded by $K m_{n,i}$
for some $K \ge 0$ ($m_{n,i}$ the cluster sizes), the row variance
$B_n^2 = \sum_i\mathbb{E}\psi_{n,i}(\beta_0)^2$ is eventually positive and $KM_n/B_n \to 0$ with
$M_n$ the largest cluster size. Assume each $\beta \mapsto \psi_{n,i}(\beta)$ is differentiable with
derivative $\psi'_{n,i}(\beta)$, write $\Psi_n = \sum_{i\lt n}\psi_{n,i}$ and
$\Psi_n' = \sum_{i\lt n}\psi'_{n,i}$, and assume $\Psi_n$ is nonincreasing, $\hat\beta_n$ is almost
everywhere measurable and a root with probability tending to one,
$\Psi_n(\beta_0 - \varepsilon) > 0 > \Psi_n(\beta_0 + \varepsilon)$ with probability tending to one
for every $\varepsilon > 0$, and for deterministic $D_n$, positive for all large $n$, for every
$\varepsilon > 0$ there is $\delta > 0$ with
$P(\exists\beta \in [\beta_0-\delta,\beta_0+\delta]: |\Psi_n'(\beta)+D_n| > \varepsilon D_n) \to 0$.
Then $D_n(\hat\beta_n - \beta_0)/B_n$ converges in distribution to a standard normal variable, that
is, $\hat\beta_n$ is asymptotically normal with sandwich variance $B_n^2/D_n^2$.
