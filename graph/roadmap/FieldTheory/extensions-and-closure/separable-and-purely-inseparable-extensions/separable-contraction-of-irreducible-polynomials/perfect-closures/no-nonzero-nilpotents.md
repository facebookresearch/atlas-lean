# The perfect closure is reduced

Let $R$ be a commutative ring with identity of prime characteristic $p$. Let $R^{\mathrm{pf}}$ be the ring obtained as the direct limit of Frobenius on $R$. It is reduced: if $z\in R^{\mathrm{pf}}$ and $z^j=0$ for some positive integer $j$, then $z=0$. The input ring $R$ may itself contain nonzero nilpotents.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, Lemma 4.22 and its proof, pp. 15–16, specifically the vanishing of the nilradical of the perfect closure.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.instReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L395 "PerfectClosure.instReduced").
