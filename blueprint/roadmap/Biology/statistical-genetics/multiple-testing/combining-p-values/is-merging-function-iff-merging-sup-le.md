# p-value merging functions through the worst case over dependence

**p-value merging functions through the worst case over dependence** (Vovk and Wang 2020,
Eq. (5)). A function $F : [0, 1]^K \to \mathbb{R}$ is a merging function if and only if it is
increasing, Borel measurable and nonnegative and, for every $\varepsilon \in (0, 1)$, the
supremum of $\mathbb{P}(F(U_1, \dots, U_K) \le \varepsilon)$ is at most $\varepsilon$, the
supremum taken over all probability spaces $(\Omega, \mathbb{P})$ with $\Omega$ in `Type` and
all random variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each uniformly distributed on
$[0, 1]$, with arbitrary dependence (`mergingSup`).
