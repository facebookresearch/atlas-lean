# Scornet-Biau-Vert consistency of Breiman's random forests

Breiman's original random forest algorithm, with CART splits on subsamples, is $L^2$-consistent for additive regression models when the number of leaves grows slowly relative to the subsample size.

**Theorem (Scornet–Biau–Vert).** Let $X$ be uniform on $[0,1]^d$ and $Y=\sum_{j=1}^dm_j(X^{(j)})+\varepsilon$, with each $m_j$ continuous and $\varepsilon\sim N(0,\sigma^2)$ independent of $X$. Let $m_n$ be Breiman's random forest estimate: each tree is grown on a subsample of size $a_n$ drawn without replacement, choosing at each node a random subset of coordinates and the CART split maximizing the decrease in empirical variance, stopping when the tree has $t_n$ leaves; the forest averages infinitely many trees. If $a_n\to\infty$, $t_n\to\infty$ and

$$
\frac{t_n(\log a_n)^9}{a_n}\to0,
$$

then $\mathbb E\,(m_n(X)-m(X))^2\to0$, where $m=\sum_jm_j$. Under an additional assumption controlling the CART splits, the same conclusion holds for fully grown trees ($t_n=a_n$) provided $a_n\to\infty$ and $a_n\log n/n\to0$.

## Expansion

Define the CART split criterion and the theoretical (population) CART splits. Show that for additive models, cells of trees built with theoretical splits have vanishing variation of $m$ (a key lemma exploiting additivity). Prove that empirical CART splits are close to theoretical ones uniformly, by a stochastic equicontinuity argument. Combine with a variance bound depending on $t_n$, $a_n$ and the Gaussian noise, which produces the logarithmic factor.

## Depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Proof depends on

- [Information gain of a split](../../supervised-learning/information-gain-in-decision-trees/info-gain.md)

## Sources

- E. Scornet, G. Biau and J.-P. Vert, *Consistency of random forests*, Annals of Statistics 43(4) (2015), main theorems (Section 3). <https://doi.org/10.1214/15-AOS1321>
