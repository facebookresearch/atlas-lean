# Optimal martingale plans split mass in at most k points

Let $\mu \preceq_C \nu$ be probability measures with finite first moment and $c(x, y) = h(y - x)$ with $h$ twice continuously differentiable, satisfying the sufficient integrability condition of the [martingale optimal transport problem](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md). Assume that every affine function meets the graph of $h'$ in at most $k$ points. If $\pi$ is an optimal martingale transport plan of finite cost, then $\pi$ has a disintegration $(\pi_x)_{x \in \mathbb R}$ such that for every $x$, $\mu(\{x\}) > 0$ or $\pi_x$ has at most $k$ support points. In particular, if $\mu$ has no atoms, every disintegration of $\pi$ has $|\operatorname{spt}(\pi_x)| \le k$ for $\mu$-almost every $x$.

## Depends on

- [The martingale optimal transport problem and competitors](../left-curtain-martingale-coupling/martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)
- [Two-sided accumulation of fibers of uncountably many sizes](../left-curtain-martingale-coupling/two-sided-accumulation-of-fibers.md)

## Proof

Let $\Gamma$ be a set given by the variational lemma, and let $A$ be the set of $x$ with $\mu(\{x\}) = 0$ and $|\Gamma_x| \ge k + 1$. Suppose $A$ is uncountable. The accumulation lemma, applied to $\{(x, y) \in \Gamma : x \in A\}$ with $k + 1$ points, gives $a$ and $b_0 < \dots < b_k$ in $\Gamma_a$ that are approximated by points $a' \ne a$ on either side of $a$ with $b'_0 < \dots < b'_k$ in $\Gamma_{a'}$. For $b \in [b_0, b_k]$ let $\lambda(b) \in [0, 1]$ with $b = \lambda(b) b_k + (1 - \lambda(b)) b_0$, and

$$E(b) = h'(b - a) - \lambda(b)\, h'(b_k - a) - (1 - \lambda(b))\, h'(b_0 - a).$$

$E(b_0) = E(b_k) = 0$, so if $E(b_i) = 0$ for $i = 1, \dots, k - 1$, the affine function through $(b_0 - a, h'(b_0 - a))$ and $(b_k - a, h'(b_k - a))$ would meet the graph of $h'$ at the $k + 1$ points $b_i - a$. Hence $E(b_i) = D \ne 0$ for some $0 < i < k$, and by continuity $|E(b)| \ge |D|/2$ for $b$ near $b_i$.

For $a'$ close to $a$ and $b$ close to $b_i$, consider

$$\alpha = \lambda \delta_{(a, b_k)} + (1 - \lambda) \delta_{(a, b_0)} + \delta_{(a', b)}$$

 and its competitor

$$\alpha' = \lambda \delta_{(a', b_k)} + (1 - \lambda) \delta_{(a', b_0)} + \delta_{(a, b)},$$

with $\lambda = \lambda(b)$: both have first marginal $\delta_a + \delta_{a'}$, the same second marginal, and conditional mean $b$ at $a$ and at $a'$. By Taylor's theorem with the bound $K$ of $|h''|$ on a compact neighbourhood of the points involved,

$$\int c\,d\alpha - \int c\,d\alpha' = (a - a')\, E(b) + R, \qquad |R| \le 3K (a - a')^2 .$$

Choose $a'$ on the side of $a$ with $\operatorname{sign}(a - a') = \operatorname{sign}(D)$, with $|a - a'| < |D|/(12 K)$, and with a point $b = b'_i \in \Gamma_{a'}$ close enough to $b_i$, as the accumulation lemma allows. Then

$$\int c\,d\alpha - \int c\,d\alpha' \ge |a - a'| |D|/2 - 3K (a - a')^2 > 0,$$

while $\alpha$ is supported in $\Gamma$, contradicting the variational lemma. So $A$ is countable, hence $\mu$-null. Removing $A \times \mathbb R$ from $\Gamma$, $\pi$ is still concentrated on $\Gamma$, so $\pi_x$ is concentrated on the finite set $\Gamma_x$ for $\mu$-almost every $x$; redefining $\pi_x$ on the remaining null set of non-atoms gives the stated disintegration.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 7.1, Theorem 7.1 and its proof.
