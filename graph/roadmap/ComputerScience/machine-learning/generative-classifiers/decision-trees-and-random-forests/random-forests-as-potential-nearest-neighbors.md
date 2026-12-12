# Lin-Jeon: random forests are adaptive potential nearest neighbors

Random forests with non-adaptive splits are weighted potential-nearest-neighbor estimators, and such estimators with fixed terminal node size obey a variance lower bound that rules out polynomial rates.

**Theorem (Lin–Jeon).** For a finite point set $S\subset\mathbb R^d$, call $X_i\in S$ a $k$-potential nearest neighbor ($k$-PNN) of $x$ relative to $S$ if fewer than $k$ points of $S$ other than $X_i$ lie in the closed axis-aligned hyperrectangle with opposite corners $x$ and $X_i$. Let $\mathcal D_n=\{(X_i,Y_i)\}_{i=1}^n$.

1. A tree grown on a sample $S\subseteq\{X_1,\dots,X_n\}$ by axis-parallel splits that do not depend on the responses, with terminal nodes holding at most $k$ sample points, predicts at $x$ an average of responses of $k$-PNNs of $x$ relative to $S$. Hence a forest of such trees is a weighted average $\sum_iw_i(x)Y_i$ with nonnegative weights summing to one; if every tree uses the full sample, the weights are supported on the $k$-PNNs of $x$ relative to $\{X_1,\dots,X_n\}$.
2. If $X$ has a density bounded above and below on $[0,1]^d$ and $\operatorname{Var}(Y\mid X)\ge\sigma^2>0$, then every estimator $\hat m(x)=\sum_iw_i(x)Y_i$ whose weights depend only on $X_1,\dots,X_n$, sum to one and are supported on the full-sample $k$-PNNs of $x$, with $k$ fixed, satisfies at $P_X$-almost every interior $x$

$$
\mathbb E\big(\hat m(x)-m(x)\big)^2\ge\frac{c\,\sigma^2}{k(\log n)^{d-1}}
$$

for a constant $c>0$ depending on $d$ and the density bounds. Since this lower bound decays only logarithmically, such estimators (in particular full-sample non-adaptive forests with fixed terminal node size) cannot attain any polynomial rate $n^{-\gamma}$, $\gamma>0$, for $d\ge2$. The bound tends to zero, so it is a rate obstruction, not an inconsistency result.

## Expansion

Show that a sample point sharing a terminal node with $x$ in a tree grown on $S$ must be a $k$-PNN of $x$ relative to $S$: otherwise at least $k$ other points of $S$ lie in the rectangle spanned by $x$ and that point, and every response-independent axis-parallel split separating any of them from $x$ also separates the point. Bound the expected number of full-sample $k$-PNNs of $x$ by order $k(\log n)^{d-1}$ using the theory of maximal (record) points of random samples. The variance of a convex combination of independent noises supported on $N$ points is at least $\sigma^2/N$; apply Jensen over $N$.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Proof depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Sources

- Y. Lin and Y. Jeon, *Random forests and adaptive nearest neighbors*, Journal of the American Statistical Association 101(474) (2006), main theorems. <https://doi.org/10.1198/016214505000001230>
