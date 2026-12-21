# Sequential Rademacher complexity

Let $Z$ be nonempty, $\varnothing\ne\mathcal G\subseteq\mathbb R^Z$ and $T\ge 1$ an integer. Draw $T$ independent signs $\varepsilon_t$, each uniform on $\{-1,1\}$. On a $Z$-valued tree $\mathbf z$ of depth $T$, the sequential Rademacher complexity is

$$
\mathfrak R_T(\mathcal G,\mathbf z)
=\mathbb E_{\varepsilon}\left[\sup_{g\in\mathcal G}\frac{1}{T}
\sum_{t=1}^T \varepsilon_t g(\mathbf z_t(\varepsilon))\right].
$$

Here $\mathbf z_t(\varepsilon)$ uses only signs before $t$. The supremum inside the expectation uses one function for the whole path. The expectation is the average over the $2^T$ sign vectors, so $\mathfrak R_T(\mathcal G,\mathbf z)$ lies in $(-\infty,+\infty]$, and it is $+\infty$ when the inner supremum is $+\infty$ on some path. The complexity of the class is

$$
\mathfrak R_T(\mathcal G)=\sup_{\mathbf z}\mathfrak R_T(\mathcal G,\mathbf z),
$$

where the supremum ranges over all $Z$-valued trees of depth $T$.

## Depends on

- [Z-valued trees for sequential prediction](sign-indexed-tree.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Rademacher distribution](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-distribution.md)
- [Product Rademacher distribution](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-product-distribution.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §3, p. 158 (complexity on a tree and over trees).
