# Finiteness of homomorphisms from a finite projective module

Let $R$ be a commutative ring with identity, and let $P$ and $N$ be finitely generated $R$-modules, with $P$ projective. The $R$-module $\operatorname{Hom}_R(P,N)$ of linear maps is finitely generated. If $N$ is finitely presented, then $\operatorname{Hom}_R(P,N)$ is finitely presented as well.

## Depends on

- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../module.md)
- [Linear map](../linear-map.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Projectivity via a section of the canonical free cover](projective-modules-and-the-canonical-free-cover.md)

## Proof depends on

- [Lifting a map from a projective semimodule through a surjection](projective-lifting.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Finite presentation of the kernel in a split sequence](finite-presentation-for-split-kernels.md)
- [Quotient module](../quotient-module.md)

## Expansion

- Prove that there is a surjective $R$-linear map $\alpha:R^m\to P$ for some $m$ (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 177).
- Prove that, with $K=\ker\alpha$, the exact sequence $0\to K\to R^m\xrightarrow{\alpha}P\to0$ splits (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 177).
- Prove that $\operatorname{Hom}_R(R^m,N)\cong\operatorname{Hom}_R(P,N)\oplus\operatorname{Hom}_R(K,N)$ (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 177).
- Prove that $\operatorname{Hom}_R(R^m,N)\cong N^m$ (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 177).
- Prove that $\operatorname{Hom}_R(P,N)$ is a [quotient](../quotient-module.md) of $\operatorname{Hom}_R(R^m,N)$ (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 178).
- Prove that a finite presentation $F_2\to F_1\to N\to0$ gives an exact sequence $\operatorname{Hom}_R(R^m,F_2)\to\operatorname{Hom}_R(R^m,F_1)\to\operatorname{Hom}_R(R^m,N)\to0$ (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 178).
- Prove that $\operatorname{Hom}_R(R^m,F)$ is free of finite rank when $F$ is free of finite rank (Altman and Kleiman, 2013, solution to Exercise (5.24), p. 178).

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (5.24), p. 28, and its solution, pp. 177–178.
