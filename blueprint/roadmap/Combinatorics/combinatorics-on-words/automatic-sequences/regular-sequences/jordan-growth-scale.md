# A Jordan block realizes power-logarithmic growth

Fix $k\ge 2$, $\sigma\in\mathbb R$ and an integer $\ell\ge 0$. Put $a=k^\sigma$. There is a $k$-regular sequence $h$ with a linear representation over $\mathbb Z[a]$ such that $h(n)$ is eventually positive and

$$
h(n)\in\Theta\!\left(n^\sigma(\log n)^\ell\right).
$$

If $s$ is the number of digits in the standard base-$k$ expansion of $n$ (zero digits at $n=0$), take $h(n)=0$ for $s<\ell$ and $h(n)=\binom{s}{\ell}a^{s-\ell}$ otherwise. The representation is effective when $a$ is given as a real algebraic number.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)

## Proof depends on

- [Jordan block](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/jordan-block.md)
- [Sequences with linear representations are regular over a Noetherian ring](is-kregular-sequence-over-2.md)

## Proof outline

Use the same $(\ell+1)$-dimensional Jordan block $J=aI+U$ for every digit, with ones on the superdiagonal of $U$. The top-right entry of $J^s$ is the coefficient of $U^\ell$ in the binomial expansion, giving the stated formula. For $n>0$ one has $k^{s-1}\le n<k^s$. Thus $a^s$ is within constant factors of $n^\sigma$, even for negative $\sigma$, while $\binom{s}{\ell}$ is within constant factors of $(\log n)^\ell$ for large $n$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), Remark 3.1.
