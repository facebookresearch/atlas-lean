# Projected AdaGrad-Norm iterates

Let $E$ be a real inner product space, $P:E\to E$ a map,
$g_t:E\to E$ a sequence of maps, $\gamma,\varepsilon$ real parameters, and $x_0\in E$ the start.
At round $t$, write $h_t=g_t(x_t)$ and $S_t=\varepsilon+\sum_{s=0}^{t}\lVert h_s\rVert^2$.
The next point is $x_{t+1}=P(x_t-(\gamma/\sqrt{S_t})h_t)$.
The step size is zero when $S_t\le 0$: division by zero and the square root of a negative real
are read as zero.

## Sources

- R. Ward, X. Wu and L. Bottou, “AdaGrad stepsizes: sharp convergence over nonconvex landscapes”, JMLR 21 (2020), 1–30; arXiv:1806.01811v8, §1.1. Their unprojected stochastic method starts from $b_0>0$ and uses $\eta/b_{j+1}$ for a scale $\eta$ and observed gradients $G_j$, with $b_{j+1}^2=b_j^2+\lVert G_j\rVert^2$.
- F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213v10, §4.2.1, Theorem 4.14. For diameter $D$, the projected method uses the zero-offset step size $D/(\sqrt{2}\sqrt{\sum_{s=0}^{t}\lVert h_s\rVert^2})$ in the indexing above and skips zero-gradient rounds.
