# Threshold comparison for Thompson sampling

Let the real scores $q_j$ of finitely many
arms be independent with laws $Q_j$. Let $W_j$ be the event that $q_j$ strictly exceeds every
other score. For distinct arms $i,b$ and a real threshold $y$, put $G=\{q_i\le y\}$ and
$p=Q_b((y,\infty))$, so that $1-p=Q_b((-\infty,y])$. Then
$p\,\Pr(W_i\cap G)\le (1-p)\,\Pr(W_b\cap G)$. The strict-winner events exclude ties. The bound
also holds for laws with atoms and for $p=0$ or $p=1$.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, doi:10.1145/3088510; corrected author copy, pp. A:7–A:8, Lemma 2.8 and its proof (conditional comparison with the optimal arm, stated as a ratio for Thompson draws). The source does not state the cross-multiplied inequality for any two distinct arms, any real threshold and arbitrary independent score laws.
