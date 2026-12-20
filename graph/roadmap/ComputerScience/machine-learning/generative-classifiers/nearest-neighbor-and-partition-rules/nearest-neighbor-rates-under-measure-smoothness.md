# Chaudhuri-Dasgupta convergence rates for nearest neighbor classification

Measuring smoothness of the regression function relative to the data distribution yields k-NN rates in any metric measure space and universal consistency wherever Lebesgue differentiation holds.

**Theorem (Chaudhuri–Dasgupta).** Let $(\mathcal X,\rho,\mu)$ be a separable metric measure space, $(X,Y)\in\mathcal X\times\{0,1\}$ with $X\sim\mu$ and $\eta(x)=\mathbb P(Y=1\mid X=x)$, and let the $k$-NN rule break distance ties uniformly at random and vote ties by a fixed rule.

1. If $\mathcal X$ satisfies the Lebesgue differentiation theorem for $\mu$ (averages of $\eta$ over balls centered at $x$ converge to $\eta(x)$ for $\mu$-a.e. $x$), then the $k$-NN rule is universally consistent whenever $k\to\infty$ and $k/n\to0$.
2. (upper bound) Suppose $\eta$ is $(\alpha,L)$-smooth: $|\eta(B)-\eta(x)|\le L\,\mu(B)^{\alpha}$ for every closed ball $B$ centered at $x$ in the support, where $\eta(B)$ is the average of $\eta$ over $B$; and suppose the margin condition $\mu(\{x:|\eta(x)-1/2|\le t\})\le Ct^{\beta}$ for $t\in[0,1]$. Then with $k\asymp n^{2\alpha/(2\alpha+1)}$,

$$
\mathbb E\,L(g_{n,k})-L^*\le C'\,n^{-\alpha(\beta+1)/(2\alpha+1)}.
$$

3. (lower bound) The exponent cannot be improved in general: the source constructs explicit families of distributions on Euclidean space, satisfying the smoothness and margin conditions, on which every classifier has expected excess risk at least of order $n^{-\alpha(\beta+1)/(2\alpha+1)}$. This is a statement about those rich families, not about every metric measure space (on a one-point space, for instance, the rate is exponential).

## Expansion

Define the probability-radius $r_p(x)=\inf\{r:\mu(B(x,r))\ge p\}$ and the effective boundary where $|\eta-1/2|$ is small relative to the bias at scale $k/n$. Show that outside the effective boundary, k-NN agrees with the Bayes rule with high probability by a Chernoff bound on the vote and the smoothness condition on the bias. Integrate the error probability against the margin condition to get the rate. The lower bound is a hypercube construction on Euclidean space with posteriors perturbed near $1/2$.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Proof depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Stone's theorem on universal consistency of local averaging rules](stone-universal-consistency-theorem.md)

## Sources

- K. Chaudhuri and S. Dasgupta, *Rates of convergence for nearest neighbor classification*, Advances in Neural Information Processing Systems 27 (2014), main theorems on consistency, upper and lower bounds. [https://proceedings.neurips.cc/paper_files/paper/2014/hash/2b764b803acec2d590f02b160f8a3700-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2014/hash/2b764b803acec2d590f02b160f8a3700-Abstract.html)
