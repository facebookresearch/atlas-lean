# Congruences above a given relation correspond to congruences on its quotient

Let $C$ be a congruence on a unital semiring $R$; multiplication in $R$ need not be associative or commutative. There is an order isomorphism between the congruences $D$ on $R$ with $C\subseteq D$ and all congruences on $R/C$, both ordered by inclusion of related pairs. It sends $D$ to the relation defined by

$$
 [x]_C\sim[y]_C\quad\Longleftrightarrow\quad x\mathrel D y.
$$

In the other direction a congruence on $R/C$ is pulled back along $q_C:R\to R/C$. This is a correspondence for **relations**, not a correspondence whose inputs are ideals.

## Related results

- [Ideals of a quotient ring correspond to ideals containing the kernel](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/correspondence-theorem-for-ideals-of-a-quotient.md)

## Sources

- Stanley Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definition 6.13 and Lemma 6.14, p. 47, and the Correspondence Theorem 6.20 with its proof, pp. 49–50, specialized to semiring operations.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingCon.correspondence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Congruence/Hom.lean#L131 "RingCon.correspondence").
