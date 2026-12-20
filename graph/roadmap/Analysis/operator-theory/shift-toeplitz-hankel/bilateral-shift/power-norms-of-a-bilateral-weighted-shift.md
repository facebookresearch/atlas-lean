# Power norms of a bilateral weighted shift

Let $(w_j)_{j\in\mathbb Z}$ be a bounded sequence of complex numbers. On
$\ell^2(\mathbb Z;\mathbb C)$ let $T=SD_w$, where $D_w$ multiplies coordinate
$j$ by $w_j$ and $S$ shifts one place to the right. Thus $Te_j=w_j e_{j+1}$
for the standard basis vectors $e_j$.

For every integer $m\ge 1$, the operator norm of $T^m$ is

$$
\|T^m\|=\sup_{j\in\mathbb Z}\left|\prod_{k=0}^{m-1}w_{j+k}\right|.
$$

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)

## Proof depends on

- [Coordinates of a diagonal operator](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md)
- [Bilateral translation preserves the norm](../bilateral-shift-on-l2-z/bilateral-shift-norm.md)
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), Definition 2.2.1 and Remark 2.2.3(1), pp. 4–6, for the forward shift with $p=2$. [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529): *RACSAM* **117** (2023).
