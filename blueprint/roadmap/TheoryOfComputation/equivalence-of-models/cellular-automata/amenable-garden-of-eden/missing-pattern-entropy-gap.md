# A missing pattern on each tile forces an entropy gap

Let $G$ be a countable group with a right Følner sequence $\mathcal F$, let $A$ be a finite alphabet with $|A|\ge2$, and let $\varnothing\ne X\subseteq A^G$. Suppose $E\subseteq G$ is finite and nonempty and $T$ is an [$E$-tiling](separated-covering-sets.md) such that

$$
X_{tE}\subsetneq A^{tE}\quad\text{for every }t\in T.
$$

Then $h_{\mathcal F}(X)<\log|A|$. No shift invariance of $X$ is assumed.

## Proof sketch

The disjoint interior tiles $tE\subseteq F_n$ each admit at most $|A|^{|E|}-1$ patterns. All other coordinates admit at most $|A|$ choices each, whence

$$
|X_{F_n}|\le |A|^{|F_n|-|T_n||E|}
 (|A|^{|E|}-1)^{|T_n|}.
$$

Let $c=-\log(1-|A|^{-|E|})>0$. After normalization, the logarithm is at most $\log|A|-c|T_n|/|F_n|$. Positive density of interior tiles makes the last term at least $c\alpha>0$ for all sufficiently large $n$.

## Depends on

- [Pattern entropy](pattern-entropy.md)
- [Separated covering sets](separated-covering-sets.md)

## Proof depends on

- [Positive density of interior tiles](positive-density-of-tiles.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Proposition 5.16 and equation (5.18). Nonempty $X$ and $|A|\ge2$ keep the logarithmic estimate in the real numbers.
