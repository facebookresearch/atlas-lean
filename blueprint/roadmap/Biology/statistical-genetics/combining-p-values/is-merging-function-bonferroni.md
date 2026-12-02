# The Bonferroni p-value merging function

For $K \ge 1$, the function
$p \mapsto K \cdot \min(p_1, \dots, p_K)$ on $[0, 1]^K$ is a merging function: for random
variables $U_1, \dots, U_K$, each uniform on $[0, 1]$, with arbitrary dependence,
$\mathbb{P}(K \cdot \min_k U_k \le t) \le \sum_k \mathbb{P}(U_k \le t / K) = K \cdot (t / K) = t$
for every $t \in [0, 1]$ (Vovk and Wang 2020, Eq. (1), and the case $r = -\infty$ of their
Proposition 8).
