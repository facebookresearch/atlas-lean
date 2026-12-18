# Sample size for expected excess risk of unprojected SGD

Let $d\ge 1$ be an integer, let $B,\rho,\varepsilon>0$, and use the Euclidean inner product and norm on $\mathbb R^d$. Let $H$ be a nonempty closed convex subset of $\{w\in\mathbb R^d:\|w\|\le B\}$. Let $D$ be a probability distribution on a measurable example space $Z$. Suppose the jointly measurable loss $\ell:\mathbb R^d\times Z\to\mathbb R$ is convex in its first argument and satisfies $|\ell(u,z)-\ell(w,z)|\le\rho\|u-w\|$ for all $u,w\in\mathbb R^d$ and $z\in Z$. Assume $\mathbb E_{z\sim D}|\ell(0,z)|<\infty$, and define $L_D(w)=\mathbb E_{z\sim D}[\ell(w,z)]$. For an integer $m\ge 1$ with $m\ge B^2\rho^2/\varepsilon^2$, draw $z_1,\ldots,z_m$ independently with law $D$. Set $w_1=0$ and, for each $t=1,\ldots,m$, choose $v_t$ measurably from the first $t$ examples so that $\ell(u,z_t)\ge\ell(w_t,z_t)+\langle v_t,u-w_t\rangle$ for every $u\in\mathbb R^d$. Set $w_{t+1}=w_t-Bv_t/(\rho\sqrt m)$. Then $\bar w=m^{-1}\sum_{t=1}^m w_t$ satisfies

$$
\mathbb E[L_D(\bar w)]\le \min_{u\in H}L_D(u)+\varepsilon.
$$

The expectation is over the sample; the average is not required to lie in $H$.

## Depends on

- [Convex-Lipschitz-bounded and convex-smooth-bounded learning problems](convex-lipschitz-bounded-and-convex-smooth-bounded-learning.md)

## Proof depends on

- [Expected comparator bound for averaged unprojected SGD](unprojected-sgd-comparator-rate.md)

## Sources

- Shai Shalev-Shwartz and Shai Ben-David, Understanding Machine Learning: From Theory to Algorithms, Cambridge University Press (2014), ISBN 978-1-107-05713-5, §14.5.1, Corollary 14.12 and the fresh-sample subgradient argument; §14.2.2, Lemma 14.7.
