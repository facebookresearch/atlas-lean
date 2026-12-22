# Schanuel’s comparison of two projective presentations

Let $M$ be a module over a commutative ring $R$ with identity. For $j=1,2$, suppose $0\to K_j\xrightarrow{i_j}P_j\xrightarrow{q_j}M\to0$ is short exact and $P_j$ is projective. There are $R$-linear isomorphisms $u:K_1\oplus P_2\to P_1\oplus K_2$ and $v:P_1\oplus P_2\to P_1\oplus P_2$ satisfying

$$
v\circ(i_1\oplus 1_{P_2})=(1_{P_1}\oplus i_2)\circ u,
\qquad (0,q_2)\circ v=(q_1,0).
$$

Here $(q_1,0)$ sends $(x,y)$ to $q_1(x)$ and $(0,q_2)$ sends it to $q_2(y)$. Thus the two enlarged presentations are isomorphic by a map inducing the identity on $M$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../module.md)
- [Linear map](../linear-map.md)
- [Exact pair of maps and exact sequences of groups](../exact-sequence-groups.md)
- [Projectivity via a section of the canonical free cover](projective-modules-and-the-canonical-free-cover.md)

## Proof depends on

- [Lifting a map from a projective semimodule through a surjection](projective-lifting.md)

## Expansion

The statement uses binary direct sums of modules. The proof uses automorphisms of the sum of the two projectives obtained from lifts, and their restrictions to the kernels (Altman–Kleiman, proof of (5.25), pp. 28–29).

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Lemma (5.25), pp. 28–29, including the commutative diagram.
- The Stacks Project, [Commutative Algebra, Lemma 10.109.1 (Tag 00O3)](https://stacks.math.columbia.edu/tag/00O3), revision 58aa52616ac4dd2abbe09658e4f090f126371076, the diagram of the two enlarged short exact sequences.
