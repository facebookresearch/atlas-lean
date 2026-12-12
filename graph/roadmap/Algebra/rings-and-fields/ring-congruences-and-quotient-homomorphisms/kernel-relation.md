# The kernel congruence of a semiring homomorphism

Let $f:R\to S$ preserve zero, one, addition and multiplication between unital semirings whose multiplication is not required to be associative or commutative. The **kernel congruence** $K_f$ on $R$ is the pullback along $f$ of equality on $S$: it relates $x$ to $y$ precisely when $f(x)=f(y)$. Thus its elements as a relation are pairs in $R\times R$, not elements of a zero fibre.

## Related results

- [First isomorphism theorem for commutative rings](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/first-isomorphism-theorem-for-rings.md)

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definition 6.7 and Theorem 6.8, p. 44; p. 45 compares this kernel with ring-theoretic terminology.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L55 "RingCon.ker").
