# SpectralUCB

Let $K, N, T \ge 1$ be integers, let $x_1, \dots, x_K \in \mathbb{R}^N$ be the features of $K$ arms, with
$\lVert x_v \rVert_2 \le 1$ for every arm $v$, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$0 < \lambda_1 \le \dots \le \lambda_N$ and $\lambda = \lambda_1$, and let $\delta \in (0, 1)$, $R \ge 0$ and $C \ge 0$.
Let $d$ be the [effective dimension](effective-dimension.md) of $\lambda_1, \dots, \lambda_N$ for the horizon $T$, and
for $t \ge 1$ let

$$
c_t = 2R \sqrt{d \log(1 + t/\lambda) + 2 \log(1/\delta)} + C.
$$

SpectralUCB plays an arm $v_t$ in each round $t = 1, \dots, T$ and observes a reward $r_t$. In round $t$, with
$V_t = \Lambda + \sum_{s=1}^{t-1} x_{v_s} x_{v_s}^{\mathsf T}$ and $\hat\alpha_t = V_t^{-1} \sum_{s=1}^{t-1} r_s x_{v_s}$,
it plays an arm $v_t$ maximizing

$$
\langle x_v, \hat\alpha_t \rangle + c_t \lVert x_v \rVert_{V_t^{-1}}
$$

over $v \in \{1, \dots, K\}$, where $\lVert u \rVert_M = (u^{\mathsf T} M u)^{1/2}$.

In the spectral setting of the source, each arm is a node of a graph on $N$ vertices with Laplacian
$L = Q \Lambda_L Q^{\mathsf T}$, where $Q$ is orthogonal and $\Lambda_L$ is diagonal with entries
$0 = \lambda^L_1 \le \dots \le \lambda^L_N$; the features are the rows of $Q$, so $K = N$, and
$\Lambda = \Lambda_L + \lambda I$ for a parameter $\lambda > 0$.

## Depends on

- [Effective dimension of a diagonal regularizer](effective-dimension.md)
- [Gram matrix of the actions](elliptical-gram.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Related topics

- [Weighted Laplacian of a multigraph](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md): with one edge of weight $w_{ij}$ between each pair of nodes, its weighted Laplacian is the Laplacian $D - W$ of the graph instance above.

## Sources

- M. Valko, R. Munos, B. Kveton and T. Kocák, "Spectral bandits for smooth graph functions", in *Proceedings of the 31st International Conference on Machine Learning (ICML 2014)*, PMLR 32, 2014; the version read is hal-00986818v3, with the supplementary material, whose PDF pages are used here, <https://inria.hal.science/hal-00986818v3>: Section 2, the graph, its Laplacian and the features (p. 3), Section 4, the general assumption on $\Lambda$ and on $K$ feature vectors of norm at most $1$ (p. 4), and Algorithm 1, SpectralUCB (p. 5).
  - **The Gram matrix.** Algorithm 1 sets $X_t$ to the matrix with rows $x_{v_1}, \dots, x_{v_{t-1}}$, $V_t = X_t X_t^{\mathsf T} + \Lambda$ and $\hat\alpha_t = V_t^{-1} X_t^{\mathsf T} r$ (p. 5). The product with matching dimensions is $X_t^{\mathsf T} X_t$, the sum used on this page and in the source's analysis, which its Lemmas 4 and 5 write as $\Lambda + \sum_t x_t x_t^{\mathsf T}$ (p. 6).
  - **Ties.** Algorithm 1 takes an arm of largest value and fixes no rule among tied arms.
