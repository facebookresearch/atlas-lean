# Bacak's proximal point algorithms for medians and means in Hadamard spaces

In a complete CAT(0) space such as tree space, Fréchet means and geometric medians of finitely many points can be computed by cyclic or randomized proximal point algorithms, which converge to the minimizer under standard step-size conditions.

Let $(X,d)$ be a complete CAT(0) (Hadamard) space, $a_1,\dots,a_N\in X$, weights $w_k>0$, and $p\in\{1,2\}$; put $f=\sum_k f_k$ with $f_k(x)=w_k\,d(x,a_k)^p$. For $\lambda>0$ the resolvent of $f_k$ is $J_\lambda^{k}(x)=\arg\min_y\{f_k(y)+\tfrac1{2\lambda}d(x,y)^2\}$, given in closed form along the geodesic from $x$ to $a_k$. Let step sizes $\lambda_j>0$ be indexed by cycles, with $\sum_j\lambda_j=\infty$ and $\sum_j\lambda_j^2<\infty$.

**Theorem (Bačák, 2014).** Under the hypotheses above, the cyclic iteration that, in cycle $j$, applies $J_{\lambda_j}^{1},J_{\lambda_j}^{2},\dots,J_{\lambda_j}^{N}$ in turn with the same step $\lambda_j$ converges to a minimizer of $f$ from every starting point; the randomized version, which at step $j$ applies $J^{k_j}_{\lambda_j}$ with $k_j$ i.i.d. uniform on $\{1,\dots,N\}$, converges almost surely. For $p=2$ the limit is the unique Fréchet mean:

$$
x^{(j+1)}=J_{\lambda_j}^{N}\circ\cdots\circ J_{\lambda_j}^{1}\big(x^{(j)}\big)\ \longrightarrow\ x^\ast\in\operatorname*{arg\,min}_{x\in X}\ \sum_{k=1}^N w_k\,d(x,a_k)^p .
$$

Using one step size per full cycle is essential: with different step sizes on different terms, the iterates can converge to a point that does not minimize $f$. Applied to the CAT(0) space of phylogenetic trees, the theorem gives convergent algorithms for averaging trees.

## Depends on

None.

## Proof depends on

- [The proximal map of a lower semicontinuous convex function](../../../../Analysis/convex-analysis-and-variations/moreau-decomposition/proximal-map-of-a-convex-function.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hadamard spaces, convex functions and resolvents (proximal maps).
2. Cyclic and stochastic proximal point schemes for sums of convex functions.
3. Convergence proofs and application to means and medians of trees in BHV space.

## Sources

- [M. Bacak, *Computing Medians and Means in Hadamard Spaces*, SIAM Journal on Optimization (2014)](https://doi.org/10.1137/140953393)
