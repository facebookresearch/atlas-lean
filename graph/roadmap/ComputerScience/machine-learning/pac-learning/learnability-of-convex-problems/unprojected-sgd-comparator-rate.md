# Expected comparator bound for averaged unprojected SGD

Let $d,T\ge 1$ be integers, let $B,\rho>0$, and let $f:\mathbb R^d\to\mathbb R$ be convex. Use the Euclidean inner product and norm. A vector $g$ belongs to $\partial f(w)$ if $f(u)\ge f(w)+\langle g,u-w\rangle$ for every $u\in\mathbb R^d$. Set $w_1=0$ and $\eta=B/(\rho\sqrt T)$. For $t=1,\ldots,T$, take a random vector $v_t$ with $\|v_t\|\le\rho$ and $\mathbb E[v_t\mid w_t]\in\partial f(w_t)$ almost surely, and set $w_{t+1}=w_t-\eta v_t$. For $\bar w=T^{-1}\sum_{t=1}^T w_t$ and every deterministic $u\in\mathbb R^d$ with $\|u\|\le B$,

$$
\mathbb E[f(\bar w)]-f(u)\le \frac{B\rho}{\sqrt T}.
$$

The expectation is over the update vectors. The radius restricts the comparator, not the iterates or their average.

## Depends on

None.

## Proof depends on

None.

## Sources

- Shai Shalev-Shwartz and Shai Ben-David, Understanding Machine Learning: From Theory to Algorithms, Cambridge University Press (2014), ISBN 978-1-107-05713-5, §§14.3–14.3.1, Theorem 14.8 and its proof, equations (14.9)–(14.10).
