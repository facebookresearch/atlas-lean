# Minimax distortion redundancy of empirical quantizer design

For fixed $k\ge3$ and fixed dimension, designing a $k$-point vector quantizer from $n$ samples has minimax excess distortion of order $n^{-1/2}$: empirical optimization achieves it, and no method does better uniformly.

**Theorem (Bartlett–Linder–Lugosi).** Let $\mathcal P$ be the class of distributions supported in a ball of radius $T>0$ in $\mathbb R^d$, $d\ge1$, and for a $k$-point quantizer (codebook) $Q$ let $D(P,Q)=\mathbb E_P\min_{c\in Q}\|X-c\|^2$ and $D^*(P)=\inf_QD(P,Q)$. For $n\ge2$ i.i.d. samples let $\hat Q_n$ be an empirically optimal $k$-point quantizer with its centers in the ball (projecting centers onto the ball does not increase the distortion). Then:

1. there is a constant $C$ depending only on $T$ such that for all $P\in\mathcal P$,

$$
\mathbb E\,D(P,\hat Q_n)-D^*(P)\le C\sqrt{\frac{kd\log n}{n}};
$$

2. for $k\ge3$ and $n$ sufficiently large, every quantizer design method $Q_n$ (a measurable function of the sample) satisfies

$$
\sup_{P\in\mathcal P}\big(\mathbb E\,D(P,Q_n)-D^*(P)\big)\ge c\sqrt{\frac{k^{1-4/d}}{n}},
$$

with $c>0$ depending only on $T$ and $d$. Hence for fixed $k\ge3$ and $d$ the minimax distortion redundancy is of order $n^{-1/2}$. The upper bound in part 1 loses a factor $\sqrt{\log n}$ here; the sharper bound $C\sqrt{kd\log(2k)/n}$, with $C$ depending only on $T$, is derived in the Expansion. For $k=1$ it is smaller: the sample mean has excess distortion $O(1/n)$.

## Expansion

For the upper bound, write the excess distortion of the empirical minimizer as at most twice a uniform deviation over the class of functions $x\mapsto\min_{c\in Q}\|x-c\|^2$, and bound it via the VC (pseudo-)dimension of unions of $k$ balls, which is at most of order $kd\log(2k)$. In detail: for centers in the ball, the loss $\min_{c\in Q}\|x-c\|^2$ lies between $0$ and $4T^2$, and it is the integral over $u\in[0,4T^2]$ of the indicator that $x$ lies outside the union of the $k$ balls of radius $\sqrt u$ around the centers. So its uniform deviation is at most $4T^2$ times the largest difference between the empirical and the true probability of a union of $k$ balls. The expectation of this difference is $O\big(\sqrt{kd\log(2k)/n}\big)$, by chaining, without a factor $\log n$. For the lower bound, construct distributions concentrated near $k$ well-separated pairs of points and reduce quantizer design to estimating $k$ independent biased coins, applying a two-point (Assouad) argument.

## Depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Proof depends on

- [The k-means cost](../k-means-clustering/cost.md)
- [Sharp agnostic sample complexity of VC classes by chaining](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/sharp-agnostic-vc-rate-by-chaining.md): the uniform bound without a logarithmic factor, stated there for countable domains

## Sources

- P. L. Bartlett, T. Linder and G. Lugosi, *The minimax distortion redundancy in empirical quantizer design*, IEEE Transactions on Information Theory 44(5) (1998), main lower and upper bound theorems. <https://doi.org/10.1109/18.705560>
