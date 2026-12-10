# Ordinary marked series of sequences

Let $H\in R[[t]]$, with $R=\mathbb Q[u_1,\ldots,u_d]$, be the ordinary marked series of a class with no size-zero objects. Give each finite list additive size and the sum of its entries' parameter vectors. The ordinary marked series of these lists, including the empty one, is $(1-H)^{-1}$. The inverse is the unit inverse in $R[[t]]$: the constant coefficient of $1-H$ is $1$ since $[t^0]H=0$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Sequence construction for unlabelled classes](../ordinary-symbolic-method/sequence-construction.md)

## Proof depends on

- [Ordinary marked series of a disjoint sum](marked-disjoint-sum.md)
- [Ordinary marked series of a Cartesian product](marked-cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem III.1, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf); see also [Theorem I.1 and its sequence proof, pp. 27–28](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/PiTopology.lean#L173-L185) with the discrete coefficient topology.
