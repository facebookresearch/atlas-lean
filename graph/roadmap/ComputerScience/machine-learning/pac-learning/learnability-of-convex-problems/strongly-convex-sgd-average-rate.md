# Expected rate of averaged SGD for a strongly convex objective

Let $d,T\ge 1$ be integers, let $\lambda,\rho>0$, and use the Euclidean inner product and norm on $\mathbb R^d$. Let $H\subseteq\mathbb R^d$ be nonempty, closed, and convex, and let $f:\mathbb R^d\to\mathbb R$ be convex and attain its minimum over $H$ at $w^*$. Write $\partial f(w)$ for the vectors $g$ satisfying $f(u)\ge f(w)+\langle g,u-w\rangle$ for all $u\in\mathbb R^d$. Assume strong convexity in the form $f(u)\ge f(w)+\langle g,u-w\rangle+(\lambda/2)\|u-w\|^2$ for all $u,w\in\mathbb R^d$ and $g\in\partial f(w)$. Start at $w_1=0$. For each $t=1,\ldots,T$, take a random vector $v_t$ with $\mathbb E[v_t\mid w_t]\in\partial f(w_t)$ almost surely and $\mathbb E\|v_t\|^2\le\rho^2$, and set $w_{t+1}$ to the unique point in $H$ closest to $w_t-v_t/(\lambda t)$. With $\bar w=T^{-1}\sum_{t=1}^T w_t$, the expectation over the update vectors satisfies

$$
\mathbb E[f(\bar w)]-f(w^*)\le \frac{\rho^2}{2\lambda T}(1+\log T),
$$

where $\log$ is the natural logarithm.

## Depends on

None.

## Proof depends on

- [Euclidean projection does not increase distance to a feasible comparator](projection-distance-to-comparator.md)

## Sources

- Shai Shalev-Shwartz and Shai Ben-David, Understanding Machine Learning: From Theory to Algorithms, Cambridge University Press (2014), ISBN 978-1-107-05713-5, §14.4.4, Theorem 14.11 and the strong convexity inequality (14.11).
