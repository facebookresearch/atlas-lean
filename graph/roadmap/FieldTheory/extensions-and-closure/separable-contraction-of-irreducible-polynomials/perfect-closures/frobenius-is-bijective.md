# Frobenius on the perfect closure is bijective

Let $R$ be a commutative ring with identity of prime characteristic $p$. Form $R^{\mathrm{pf}}$ using the direct system of copies of $R$ linked by $a\mapsto a^p$. The endomorphism $z\mapsto z^p$ of $R^{\mathrm{pf}}$ is bijective: for each $w\in R^{\mathrm{pf}}$ there is exactly one $z\in R^{\mathrm{pf}}$ with $z^p=w$. No corresponding bijectivity is assumed on $R$.

## Related results

- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, (4.7) and the description of forward and inverse Frobenius immediately following it, p. 12.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.instPerfectRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L404 "PerfectClosure.instPerfectRing").
