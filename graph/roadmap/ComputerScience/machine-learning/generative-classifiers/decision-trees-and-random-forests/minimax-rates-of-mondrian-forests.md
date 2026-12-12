# Minimax optimal rates for Mondrian forests

Mondrian random forests attain the minimax rate for Lipschitz regression, and with averaging also for twice-differentiable regression functions, a rate single Mondrian trees cannot achieve.

**Theorem (Mourtada–Gaiffas–Scornet).** Let $X\in[0,1]^d$ and $Y=f(X)+\varepsilon$ with $\mathbb E[\varepsilon\mid X]=0$ and $\operatorname{Var}(\varepsilon\mid X)\le\sigma^2$. Let $\hat f_{\lambda,M}$ be the Mondrian forest with $M$ trees: each tree partitions $[0,1]^d$ by an independent Mondrian process of lifetime $\lambda$, and predicts by averaging responses in the cell of $x$.

1. If $f$ is $L$-Lipschitz and $\lambda_n\asymp n^{1/(d+2)}$, then for every $M\ge1$, $\mathbb E(\hat f_{\lambda_n,M}(X)-f(X))^2=O(n^{-2/(d+2)})$, the minimax rate.
2. If $f$ is twice continuously differentiable with bounded Hessian, $X$ has a positive Lipschitz density, $\lambda_n\asymp n^{1/(d+4)}$ and $M_n\gtrsim n^{2/(d+4)}$, then on the interior subcube $[\varepsilon_0,1-\varepsilon_0]^d$ the forest satisfies $\mathbb E\big[(\hat f_{\lambda_n,M_n}(X)-f(X))^2\mathbf 1\{X\in[\varepsilon_0,1-\varepsilon_0]^d\}\big]=O(n^{-4/(d+4)})$, the minimax rate for $C^2$ functions.
3. A single Mondrian tree cannot attain the rate in part 2 for general $C^2$ functions, so averaging strictly improves the rate.

## Expansion

Define the Mondrian process on the cube and its properties: cell distribution, cell diameters and the number of cells. Derive a bias–variance decomposition for Mondrian tree estimates, bounding the variance by the expected number of cells over $n$ and the bias by the expected cell diameter. For the $C^2$ result, show that averaging over independent Mondrian partitions cancels the first-order bias term by symmetry of the cell around $x$, leaving a second-order term; boundary effects explain the restriction to an interior subcube.

## Depends on

None.

## Proof depends on

- [The bias-variance decomposition](../../supervised-learning/bias-variance-decomposition/integral-sq-noise-sub.md)

## Sources

- J. Mourtada, S. Gaiffas and E. Scornet, *Minimax optimal rates for Mondrian trees and forests*, Annals of Statistics 48(4) (2020), main theorems (Sections 3–4). <https://doi.org/10.1214/19-AOS1886>
