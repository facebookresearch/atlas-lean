# The capped simplex is the convex hull of the indicator vectors of its subsets

Let $0\le r\le d$ be integers with $d\ge1$. The *capped simplex* (or hypersimplex) is

$$
\Delta_{d,r}=\Bigl\{p\in[0,1]^d:\sum_{i=1}^dp_i=r\Bigr\}.
$$

For $I\subseteq\{1,\dots,d\}$ let $\mathbf 1_I\in\{0,1\}^d$ be its indicator vector.

1. Let $c\in\mathbb R^d$ and $t\in\mathbb R$, and let $I$ have $r$ elements with $c_i\le t$ for $i\in I$ and $c_i\ge t$ for $i\notin I$. Then $\sum_ic_ip_i\ge\sum_{i\in I}c_i$ for every $p\in\Delta_{d,r}$. So the minimum of a linear function on $\Delta_{d,r}$ is the sum of its $r$ smallest coefficients.
2. $\Delta_{d,r}$ is the convex hull of the vectors $\mathbf 1_I$ with $|I|=r$, and these vectors are its extreme points.

## Depends on

- [Convex hull as the smallest convex superset](../convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Extreme points of a convex hull lie in the generating set](extreme-points-of-convex-hull-lie-in-generating-set.md), for item 2

## Expansion

Compare the statement with the place cited below. No further steps need pages.

## Sources

- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995, Example 0.11, for the hypersimplex as the convex hull of the indicator vectors.

The proof is derived here.
