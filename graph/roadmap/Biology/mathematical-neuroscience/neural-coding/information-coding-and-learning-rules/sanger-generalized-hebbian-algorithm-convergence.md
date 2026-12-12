# Sanger generalized Hebbian flow: ordered principal components as stable equilibria

For Sanger's generalized Hebbian algorithm, the averaged flow is triangular: each row is driven by the input deflated by the earlier rows. The configurations whose rows are the leading principal components in order are locally exponentially stable equilibria, and each row converges once the earlier rows are fixed at their limits.

Let $C$ be a symmetric positive definite $n \times n$ matrix with distinct eigenvalues $\lambda_1 > \lambda_2 > \dots > \lambda_n > 0$ and unit eigenvectors $e_1, \dots, e_n$, let $1 \le m \le n$, and consider the averaged generalized Hebbian flow $\dot W = W C - \operatorname{LT}(W C W^\top)\, W$ for $W(t) \in \mathbb{R}^{m \times n}$ with rows $w_1, \dots, w_m$, where $\operatorname{LT}$ keeps the diagonal and the entries below it and sets the others to zero. This is the mean of Sanger's update $W_{t+1} = W_t + \eta_t\big(y_t x_t^\top - \operatorname{LT}(y_t y_t^\top) W_t\big)$, $y_t = W_t x_t$, for inputs with mean zero and covariance $C$.

**Theorem (Sanger, 1989).** Under the hypotheses above, the rows obey the triangular system

$$
\dot w_k = \Big(I - \sum_{j < k} w_j w_j^\top\Big) C w_k - \big(w_k^\top C w_k\big) w_k \qquad (k = 1, \dots, m) ,
$$

so $w_1$ follows Oja's flow, and each later row depends on the earlier ones but not conversely. (i) Every configuration with $w_k = s_k e_k$, $s_k \in \{\pm 1\}$, is an equilibrium, and it is locally exponentially stable: the linearization is block triangular and, in the eigenbasis of $C$, the $k$-th diagonal block is $\operatorname{diag}(0, \dots, 0, \lambda_k, \dots, \lambda_n) - \lambda_k I - 2\lambda_k e_k e_k^\top$, with eigenvalues $-\lambda_k$, $-2\lambda_k$ and $\lambda_j - \lambda_k$ for $j > k$, all negative. (ii) If $w_j \equiv s_j e_j$ for $j < k$, the equation for $w_k$ becomes $\dot w = D w - (w^\top C w) w$ with $D = \operatorname{diag}(0, \dots, 0, \lambda_k, \dots, \lambda_n)$; then the component of $w$ in $\operatorname{span}(e_1, \dots, e_{k-1})$ is multiplied by a decreasing positive factor, the direction of the complementary component follows Oja's flow for $D$, and $w_k \to \pm e_k$ whenever $\langle w_k(0), e_k \rangle \ne 0$. Sanger's proof (pp. 461-462, Eqs. (5)-(7)) treats the coupled flow by this deflation argument, using that the earlier rows converge; no convergence statement for every initial condition of the coupled flow, and no stochastic convergence statement, is made here. Without further assumptions the stochastic algorithm can fail: for $m = 1$, inputs equally likely among $\pm 2e_1, \pm\sqrt{2} e_2$, $w_0 = (\sqrt{2}, 1)$ and $\eta_0 = 1/4$, an $e_1$-input can set the first coordinate to zero exactly, after which it stays zero.

## Depends on

None.

## Proof depends on

- [Convergence of the averaged Oja rule](../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)
- [Hotelling's characterization of the principal axes](../../../../Probability/linear-models-multivariate/principal-component-analysis/rayleigh-le-of-orthogonal.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Averaged ODE of the generalized Hebbian algorithm and its exact triangular row equations.
2. Linearization at the ordered configurations: block-triangular structure and negativity of the diagonal blocks.
3. Frozen-predecessor equation for row k, decay of the deflated component and Oja convergence of the complementary direction; Sanger's asymptotic deflation argument for the coupled flow.

## Sources

- [T. D. Sanger, *Optimal unsupervised learning in a single-layer linear feedforward neural network*, Neural Networks 2 (1989), 459-473](<https://doi.org/10.1016/0893-6080(89)90044-0>)
