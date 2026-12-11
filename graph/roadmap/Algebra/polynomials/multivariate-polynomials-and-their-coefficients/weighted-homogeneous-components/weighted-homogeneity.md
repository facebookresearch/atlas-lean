# Homogeneity for a choice of variable weights

Let $R$ be a commutative semiring with identity, $I$ a set of variables, $D$ an additive commutative monoid and $w:I\to D$ a choice of weights. For a finitely supported exponent vector $a:I\to\mathbb N$, write $W(a)=\sum_{i\in I}a_i w(i)$, where $a_i w(i)$ means repeated addition. A polynomial $p\in R[X_i\mid i\in I]$ is **weighted homogeneous of degree $d\in D$** if every exponent vector $a$ with a nonzero coefficient in $p$ satisfies $W(a)=d$. This condition imposes no restriction on $d$ for the zero polynomial.

## Sources

- M. Reid, [*MA4J8 Commutative Algebra*, lectures 12–13](https://mreid.warwick.ac.uk/MA4J8/Lect12-14.txt), 2021–22 course notes, “Hilbert series”, lines 111–127, for the weight of a monomial with positive integer variable degrees in a finitely generated graded algebra. The pinned definition permits any variable set and additive commutative monoid of degrees.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.IsWeightedHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/WeightedHomogeneous.lean#L122 "MvPolynomial.IsWeightedHomogeneous").
