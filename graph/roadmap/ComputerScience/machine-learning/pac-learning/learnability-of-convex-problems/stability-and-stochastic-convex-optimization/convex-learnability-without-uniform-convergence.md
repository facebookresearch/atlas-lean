# Stochastic convex optimization is learnable without uniform convergence

There are convex, Lipschitz, bounded stochastic optimization problems that regularized empirical risk minimization learns, although uniform convergence fails and some empirical risk minimizers do not generalize.

Consider stochastic convex optimization: $\mathcal{W}$ the unit ball of a separable Hilbert space, instances $z \in \mathcal{Z}$, and a loss $f(w, z)$ convex and $1$-Lipschitz in $w$ with values in $[0, 2]$; $F(w) = \mathbb{E}f(w,z)$ and $F_S(w)$ its empirical version on $n$ i.i.d. instances.

**Theorem (Shalev-Shwartz-Shamir-Srebro-Sridharan).** (i) For every problem in this class, the regularized empirical minimizer $\hat w_\lambda = \arg\min_{w \in \mathcal{W}}F_S(w) + \frac\lambda2\|w\|^2$ with $\lambda \asymp n^{-1/2}$ satisfies $\mathbb{E}[F(\hat w_\lambda)] - \inf_{w \in \mathcal{W}}F(w) = O(n^{-1/2})$, by uniform stability of strongly convex objectives. (ii) There is a problem in this class, for instance $f(w, (x, \alpha)) = \|\alpha \odot (w - x)\|$ on the unit ball of $\ell^2$, with $x = 0$ and $\alpha$ a sequence of independent fair $\{0,1\}$-valued masks, for which

$$
\sup_{w \in \mathcal{W}}|F_S(w) - F(w)| \ge c \quad \text{and} \quad \exists\,\hat w \in \arg\min_w F_S(w):\ F(\hat w) - \inf_w F(w) \ge c
$$

with probability bounded below, for every $n$ and an absolute constant $c > 0$. Hence learnability of convex problems is not explained by uniform convergence, and some exact empirical minimizers fail; this is consistent with characterizations of consistency for empirical risk minimization, which concern the empirical minimizers of the class rather than a particular regularized rule.

## Expansion

Part (i) uses that $\lambda$-strong convexity makes the regularized minimizer uniformly stable with parameter $O(1/(\lambda n))$, and the approximation cost of regularization is $\lambda/2$, so balancing gives $n^{-1/2}$. Part (ii) exploits a coordinate on which all $n$ sampled $\alpha$ vanish, which exists almost surely because $\alpha$ has infinitely many independent coordinates; moving $w$ from $0$ along that coordinate leaves the empirical risk unchanged while increasing the population risk. No fixed finite dimension works for every $n$: there finite nets of the unit ball give uniform convergence. A good expansion adds pages for the stability of strongly convex regularized minimizers and the explicit counterexample.

## Depends on

- [Stability characterizes learnability in the general learning setting](stability-characterizes-learnability-general-setting.md)
- [Convex-Lipschitz-bounded and convex-smooth-bounded learning problems](../convex-lipschitz-bounded-and-convex-smooth-bounded-learning.md)

## Proof depends on

- [Stability of regularized loss minimization](../../../generalization-bounds-and-concentration/stability-of-regularized-loss-minimization.md)
- [Stability and oracle inequality of Tikhonov-regularized loss minimization](../../../supervised-learning/regularized-loss-minimization-and-sgd/tikhonov-rlm-stability-and-oracle-inequality.md)
- [Stability characterizes learnability in the general learning setting](stability-characterizes-learnability-general-setting.md)

## Sources

- Shai Shalev-Shwartz, Ohad Shamir, Nathan Srebro, Karthik Sridharan, *Learnability, stability and uniform convergence*, Journal of Machine Learning Research 11 (2010), Section 4 (the counterexample to uniform convergence and to arbitrary ERM in stochastic convex optimization). [https://www.jmlr.org/papers/v11/shalev-shwartz10a.html](https://www.jmlr.org/papers/v11/shalev-shwartz10a.html)
