# Vector contraction for Rademacher averages

Let $n\ge 0$ and $k\ge 1$ be integers. On a nonempty set $\Theta$, take any functions $b:\Theta\to\mathbb R$ and $a_i:\Theta\to\mathbb R^k$ for $1\le i\le n$. Write $a_{ij}$ for coordinate $j$ of $a_i$. For each $i$, let $c_i:\mathbb R^k\to\mathbb R$ satisfy

$$
|c_i(u)-c_i(v)|\le\|u-v\|_2\qquad(u,v\in\mathbb R^k).
$$

Let $\varepsilon$ be a vector of $n$ independent uniform signs and $\sigma$ an $n\times k$ array of independent uniform signs, each sign taking values in $\{-1,1\}$. Then

$$
\mathbb E_{\varepsilon}\sup_{\theta\in\Theta}
\left(b(\theta)+\sum_{i=1}^n\varepsilon_i c_i(a_i(\theta))\right)
\le
\mathbb E_{\sigma}\sup_{\theta\in\Theta}
\left(b(\theta)+\sqrt{2}\sum_{i=1}^n\sum_{j=1}^k\sigma_{ij} a_{ij}(\theta)\right).
$$

Both expectations are averages over the sign choices, allowing $+\infty$ for an unbounded supremum. For $n=0$ the sums are empty.

## Depends on

- [Product Rademacher distribution](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/rademacher-type-and-cotype/rademacher-product-distribution.md)

## Proof depends on

- [First absolute moment of a weighted Rademacher sum](../../../../Probability/concentration-inequalities/boolean-cube-moment-bounds/weighted-rademacher-first-moment.md)

## Sources

- F. Bach, [*Learning Theory from First Principles*](https://www.di.ens.fr/~fbach/ltfp_book.pdf), MIT Press (2024), author PDF dated 26 May 2025, pp. 385 to 387, Lemma 13.1 and Proposition 13.1 with their proofs.
- For the common loss on a fixed sample, N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*, supplement](https://proceedings.mlr.press/v97/saunshi19a/saunshi19a-supp.pdf), ICML 2019, PMLR 97, §A.3, Theorem A.3. Its attribution is to A. Maurer, [*A Vector-Contraction Inequality for Rademacher Complexities*](https://arxiv.org/pdf/1605.00251v1), ALT 2016, read in arXiv:1605.00251v1, equation (1) and Corollary 4.
