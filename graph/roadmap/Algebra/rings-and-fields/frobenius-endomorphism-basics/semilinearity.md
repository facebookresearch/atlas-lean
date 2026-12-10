# Iterated Frobenius as a semilinear map on an algebra

Let $S$ be a commutative unital algebra over a commutative semiring $R$ with identity. Suppose both have exponential characteristic $q$. For each $n\geq0$, the map $T:S\to S$ given by $T(x)=x^{q^n}$ is an additive map semilinear over the endomorphism $r\mapsto r^{q^n}$ of $R$. In particular its scalar rule is

$$T(r\cdot x)=r^{q^n}\cdot T(x)\qquad (r\in R,\ x\in S).$$

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Theorem 19.7 and its proof, p. 512, for an algebra over a finite field and the iterate which fixes that field. The scalar twist for general semiring algebras is supplied by the pinned construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LinearMap.iterateFrobenius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Frobenius.lean#L121 "LinearMap.iterateFrobenius").
