# Minimax distortion redundancy of empirical quantizer design

Designing a $k$-point vector quantizer from $n$ samples has minimax excess distortion of order $n^{-1/2}$: empirical optimization achieves it and no method does better uniformly.

**Theorem (Bartlett–Linder–Lugosi).** Let $\mathcal P$ be the class of distributions supported in a ball of radius $T$ in $\mathbb R^d$, and for a $k$-point quantizer (codebook) $Q$ let $D(P,Q)=\mathbb E_P\min_{c\in Q}\|X-c\|^2$ and $D^*(P)=\inf_QD(P,Q)$. For $n$ i.i.d. samples let $\hat Q_n$ be an empirically optimal $k$-point quantizer. Then:

1. there is a constant $C$ depending only on $T$ such that for all $P\in\mathcal P$,

$$
\mathbb E\,D(P,\hat Q_n)-D^*(P)\le C\sqrt{\frac{kd\log n}{n}};
$$

2. for $k\ge3$ and $n$ sufficiently large, every quantizer design method $Q_n$ (a measurable function of the sample) satisfies

$$
\sup_{P\in\mathcal P}\big(\mathbb E\,D(P,Q_n)-D^*(P)\big)\ge c\sqrt{\frac{k^{1-4/d}}{n}},
$$

with $c>0$ depending only on $T$ and $d$. Hence the minimax distortion redundancy is of order $n^{-1/2}$.

## Expansion

For the upper bound, write the excess distortion of the empirical minimizer as at most twice a uniform deviation over the class of functions $x\mapsto\min_{c\in Q}\|x-c\|^2$, and bound it via the VC (pseudo-)dimension of unions of $k$ balls, of order $kd\log k$. For the lower bound, construct distributions concentrated near $k$ well-separated pairs of points and reduce quantizer design to estimating $k$ independent biased coins, applying a two-point (Assouad) argument.

## Depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Proof depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Sources

- P. L. Bartlett, T. Linder and G. Lugosi, *The minimax distortion redundancy in empirical quantizer design*, IEEE Transactions on Information Theory 44(5) (1998), main lower and upper bound theorems. <https://doi.org/10.1109/18.705560>
