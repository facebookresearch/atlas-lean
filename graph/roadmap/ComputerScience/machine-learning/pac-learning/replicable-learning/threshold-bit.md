# Threshold bit

For a real threshold $\theta$ and a real input $x$, the bit is true
exactly when $x \ge \theta$.

## Sources

- introduced here for the threshold test in R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, "Reproducibility in learning", Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2022), arXiv:2201.08430v2, Algorithm 2 and proof of Lemma 3.3 (p. 8). The test keeps the estimated probability $\hat p_x$ when $\hat p_x \ge v'$, with the threshold $v'$ uniform on $[v-\varepsilon,v+\varepsilon]$.
