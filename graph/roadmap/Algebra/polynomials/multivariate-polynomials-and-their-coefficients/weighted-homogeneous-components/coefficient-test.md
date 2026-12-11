# Coefficients of a weighted component

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. Assume equality in $D$ is decidable. Let $p\in R[X_i\mid i\in I]$, let $P_d(p)$ be its component of weight $d\in D$, and let $a$ be a finitely supported vector of nonnegative exponents. Writing $[X^a]p$ for the coefficient and $W(a)=\sum_i a_i w(i)$ for the weight, one has

$$[X^a]P_d(p)=\begin{cases}[X^a]p,&W(a)=d,\\0,&W(a)\ne d.\end{cases}$$

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, “Hilbert series”, lines 120–127, for sorting monomials by a positive integral weight. The coefficient test at monoid-valued weights is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.coeff_weightedHomogeneousComponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L384 "MvPolynomial.coeff_weightedHomogeneousComponent").
